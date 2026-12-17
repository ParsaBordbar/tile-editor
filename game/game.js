"use strict";

// Loads every map listed in levels/world.json, stitches them into one world
// (background -> foreground layers, row-major 16px cells), builds a collision
// grid from semantics.js, then runs a free-roam player + camera loop.

const CELL = 16;
const PLAYER_W = 10;
const PLAYER_H = 10;
const PLAYER_SPEED = 90;
const ZOOM_LEVELS = [1, 2, 3, 4, 6, 8];
const DEFAULT_ZOOM = 3;
const CAMERA_SMOOTH = 10;   // follow damping (1/s): higher = tighter
const LOOK_AHEAD = 0.2;     // seconds of travel to lead the player
const LOOK_AHEAD_MAX = 40;  // look-ahead cap, px per axis
const DEAD_ZONE_X = 0.3;    // fraction of view width the aim point may drift
const DEAD_ZONE_Y = 0.35;   // fraction of view height it may drift
const FIT_PADDING = 0.95;   // leave a small margin around a fitted level
const MIN_FIT_ZOOM = 0.25;  // never shrink a level below this to fit it
const MAX_FIT_ZOOM = 8;
const ZOOM_SMOOTH = 6;      // zoom easing (1/s)

// Pressure plates: stepping on a marked cell runs its action (move, clear,
// or fill a target rectangle on a layer). Modes: hold / toggle / once.
const PLATE_MODES = new Set(["hold", "toggle", "once"]);
const PLATE_ACTIONS = new Set(["move", "clear", "fill"]);

// Spikes & lava hurt the player on contact. A short invulnerability window
// and a knockback keep contact hazards from draining all health at once.
const MAX_HEALTH = 3;
const DAMAGE_INVULN = 1.1;   // s of invulnerability after a hit
const DAMAGE_FLASH = 0.35;   // s screen flash after a hit
const KNOCKBACK_DIST = 10;   // px pushed away from a hazard
const HAZARD_MARGIN = 1;     // px contact tolerance for solid hazard tiles

// Carryable items: placed on grid cells, picked up above the player's head,
// and put back down in the facing cell. Weight slows movement and adds to
// pressure-plate load.
const PLAYER_WEIGHT = 1;
const CARRY_SPEED_PENALTY = 0.22; // speed divisor per weight unit
const ITEM_WEIGHT_MAX = 99;
// Passive effects: granted by items marked with `passive` in the level JSON,
// never held, and kept for the rest of the run (they survive death/respawn).
const PASSIVE_EFFECTS = new Set(["turquoise-glow"]);
const PASSIVE_LABELS = { "turquoise-glow": "turquoise glow" };
const ORB_ANIM_FRAMES = [239, 240, 241, 242]; // Orb appearance frames

// Darkness & torch light (fully procedural — no asset).
const LIGHT_REACH = 360;     // px max flood distance from the player
const LIGHT_GROWTH = 240;    // px/s expansion while the torch is lit
const PLAYER_GLOW_R = 28;    // px ambient vision in dark rooms (torch off only)
const RAY_COUNT = 240;       // rays cast over 360°
const RAY_STEP = 2;          // px march granularity (smaller = smoother edge)
const EMBER_RATE = 10;       // spawns/s while the torch burns
const EMBER_LIFE = 1.2;      // s
const EMBER_RISE = 16;       // px/s upward drift
const EMBER_CAP = 24;

// LPC teen character pack (64px frames), drawn small against the world
// (~19px tall ≈ 1.2 tiles at scale 0.35).
const SPRITE_SCALE = 0.35;
const CHARACTER_DIR = "character/teen/standard";
const SHADOW_X = 31;        // shadow ellipse center inside the 64px frame
const SHADOW_Y = 58.5;
const WALK_FPS = 10;        // 9-frame walk cycle
const IDLE_FPS = 2;         // 2-frame idle sway

const canvas = document.getElementById("game");
const ctx = canvas.getContext("2d");
const hudCanvas = document.getElementById("hud-canvas");
const hudCtx = hudCanvas ? hudCanvas.getContext("2d") : null;
const tiles = new Map(atlas.tiles.map((tile) => [tile.id, tile]));
const sheet = new Image();
sheet.src = atlasImageData;

const world = {
  width: 0,          // cells
  height: 0,         // cells
  pixelWidth: 0,
  pixelHeight: 0,
  layerOrder: [],    // bottom -> top
  layers: new Map(), // name -> { data: Int32Array, rot: Uint8Array }
  solid: null,       // Uint8Array, 1 = blocked
  spawn: null,       // { x, y } pixels (top-left of player box)
  maps: [],          // per-manifest level rects in pixels: {x, y, w, h, title}
  plates: [],        // pressure plates in world cell coordinates
  items: [],         // carryable grid items: {x, y, tile, weight}
  chessboards: [],   // detected checkerboard rects: {x, y, w, h}
};

const player = { x: 0, y: 0, vx: 0, vy: 0 };
const health = { current: MAX_HEALTH, invuln: 0, flash: 0 };
let heldItem = null;
const playerPassives = new Set();
const camera = { x: 0, y: 0, zoom: DEFAULT_ZOOM, zoomTarget: DEFAULT_ZOOM };
let activeLevel = -1;  // index into world.maps
let recenter = false;  // true while gliding to a newly entered level
let collisionDirty = false;

// Character animation: only walk + idle are used for now.
const anims = { walk: {}, idle: {} };
const anim = { facing: "down", moving: false, time: 0 };
const keys = new Set();
let viewport = { w: 0, h: 0, dpr: 1 };

// Pixel HUD: a fixed top strip drawn on its own canvas at an integer device
// scale, so every heart, slot, panel and glyph stays crisp at any DPR.
const HUD_HEIGHT = 30; // logical art pixels
const HUD_TILE = {
  heartFull: 290,
  heartHalf: 291,
  heartEmpty: 292,
  emptyHand: 293,
  slot: 294,
  panel: 295,
};
const HUD_HINTS = [
  "WASD MOVE  E USE  1 TORCH  +/- ZOOM",
  "WASD MOVE  E USE  1 TORCH",
  "WASD MOVE  E USE",
  "WASD MOVE",
  "WASD",
];
const HUD_KNIGHT_HINTS = [
  "WASD/ARROWS: KNIGHT JUMP",
  "WASD/ARROWS: KNIGHT",
  "WASD/ARROWS JUMP",
  "KNIGHT JUMP",
];
let hudScale = 1;
let hudViewW = 0;
let hudCssH = 0; // CSS px reserved at the top of the window for the HUD strip
let hudTitle = "loading…";
let hudItemFlash = 0;

// Torch: press 1 to light it (the flood expands 360° until walls stop it),
// press 1 again to extinguish. The light is carried by the player.
let torchLit = false;
let lightRadius = 0;         // current flood radius, grows to LIGHT_REACH
let darkOverlayCount = 0;    // dark rooms drawn by the last render (for tests)
const lightCanvas = document.createElement("canvas");
const lightCtx = lightCanvas.getContext("2d");
let rayCache = null;         // memo for castLightRays
const embers = [];
let emberAcc = 0;            // fractional spawn accumulator

// Objective claim: the level's darkness lifts at once, a turquoise bloom
// expands from the player, and the level's interior walls turn ghost — you
// walk through them, but the border ring (and every other level) stays solid.
const REVEAL_TIME = 1.2;     // s — claim bloom duration
let revealT = -1;            // seconds into the bloom; -1 = idle
let ghostRect = null;        // claimed level's cell rect {x0,y0,x1,y1} (x1/y1 exclusive)

// Chessboard level (armed by the turquoise-glow passive): walk freely, press
// E on a square to append it to the glowing path — legal only when it is a
// knight's move (2x1 squares) from the path's end. A wrong press resets the
// path to the entry square. Reaching the destination opens the right door.
const CHESS_DEST = { x: 7, y: 3 };   // destination square in board coords
let chessMode = "off";               // "off" | "active" | "done"
let chessTrail = [];                 // ordered glowing squares; [0] = entry
let chessCells = null;               // interior bounds {x0,y0,x1,y1} (x1/y1 exclusive)

function fail(message) {
  const el = document.getElementById("error");
  el.textContent = message;
  el.hidden = false;
  throw Error(message);
}

function validateLevel(level, file) {
  if (!level || level.version !== 1) fail(`${file}: unsupported version.`);
  if (!Number.isInteger(level.width) || !Number.isInteger(level.height)
      || level.width < 1 || level.width > 128 || level.height < 1 || level.height > 128) {
    fail(`${file}: invalid map size.`);
  }
  if (level.cellSize !== CELL) fail(`${file}: cellSize must be 16.`);
  if (!Array.isArray(level.layerOrder) || !level.layerOrder.length) fail(`${file}: missing layerOrder.`);
  const cells = level.width * level.height;
  for (const name of level.layerOrder) {
    const data = level.layers && level.layers[name];
    if (!Array.isArray(data) || data.length !== cells) fail(`${file}: layer "${name}" has wrong size.`);
    for (const id of data) {
      if (!Number.isInteger(id) || id < 0 || (id !== 0 && !tiles.has(id))) {
        fail(`${file}: invalid tile id ${id} in layer "${name}".`);
      }
    }
    const turns = level.rotations && level.rotations[name];
    if (turns !== undefined) {
      if (!Array.isArray(turns) || turns.length !== cells
          || turns.some((r) => !Number.isInteger(r) || r < 0 || r > 3)) {
        fail(`${file}: invalid rotations in layer "${name}".`);
      }
    }
  }
  if (level.items !== undefined) {
    if (!Array.isArray(level.items)) fail(`${file}: invalid items.`);
    const seenIds = new Set();
    const seenCells = new Set();
    for (const item of level.items) {
      if (!item || typeof item !== "object" || Array.isArray(item)) {
        fail(`${file}: invalid item.`);
      }
      const id = typeof item.id === "string" && item.id.trim() ? item.id : "item-" + (seenIds.size + 1);
      if (seenIds.has(id)) fail(`${file}: duplicate item id "${id}".`);
      seenIds.add(id);
      if (!Number.isInteger(item.x) || !Number.isInteger(item.y)
          || item.x < 0 || item.y < 0 || item.x >= level.width || item.y >= level.height) {
        fail(`${file}: invalid item position.`);
      }
      const cell = item.y * level.width + item.x;
      if (seenCells.has(cell)) fail(`${file}: duplicate item cell.`);
      seenCells.add(cell);
      if (!Number.isInteger(item.tile) || !tiles.has(item.tile)) {
        fail(`${file}: invalid item tile.`);
      }
      const weight = item.weight === undefined ? 1 : item.weight;
      if (!Number.isInteger(weight) || weight < 1 || weight > ITEM_WEIGHT_MAX) {
        fail(`${file}: invalid item weight.`);
      }
      if (item.passive !== undefined
          && (typeof item.passive !== "string" || !PASSIVE_EFFECTS.has(item.passive))) {
        fail(`${file}: unknown passive effect "${item.passive}".`);
      }
    }
  }
  if (level.plates !== undefined) {
    if (!Array.isArray(level.plates)) fail(`${file}: invalid pressure plates.`);
    const seen = new Set();
    for (const plate of level.plates) {
      if (!plate || typeof plate !== "object" || Array.isArray(plate)) {
        fail(`${file}: invalid pressure plate.`);
      }
      const inX = (value, max) => Number.isInteger(value) && value >= 0 && value < max;
      if (!inX(plate.x, level.width) || !inX(plate.y, level.height)
          || !PLATE_MODES.has(plate.mode)) {
        fail(`${file}: invalid pressure plate position or mode.`);
      }
      if (plate.minWeight !== undefined
          && (!Number.isInteger(plate.minWeight) || plate.minWeight < 1
              || plate.minWeight > ITEM_WEIGHT_MAX)) {
        fail(`${file}: invalid pressure plate weight.`);
      }
      const cell = plate.y * level.width + plate.x;
      if (seen.has(cell)) fail(`${file}: duplicate pressure plate cell.`);
      seen.add(cell);
      const action = plate.action;
      if (!action || typeof action !== "object" || Array.isArray(action)
          || !PLATE_ACTIONS.has(action.type)
          || !level.layerOrder.includes(action.layer)) {
        fail(`${file}: invalid pressure plate action.`);
      }
      if (!inX(action.x, level.width) || !inX(action.y, level.height)
          || !Number.isInteger(action.w) || !Number.isInteger(action.h)
          || action.w < 1 || action.h < 1
          || action.x + action.w > level.width || action.y + action.h > level.height) {
        fail(`${file}: invalid pressure plate target area.`);
      }
      if (action.type === "move") {
        if (!Number.isInteger(action.dx) || !Number.isInteger(action.dy)
            || action.x + action.dx < 0 || action.y + action.dy < 0
            || action.x + action.dx + action.w > level.width
            || action.y + action.dy + action.h > level.height) {
          fail(`${file}: invalid pressure plate movement.`);
        }
      }
      if (action.type === "fill") {
        if (!Number.isInteger(action.tile) || !tiles.has(action.tile)
            || !Number.isInteger(action.rotation) || action.rotation < 0 || action.rotation > 3) {
          fail(`${file}: invalid pressure plate fill tile.`);
        }
      }
    }
  }
}

async function fetchJSON(path) {
  const response = await fetch(path);
  if (!response.ok) fail(`Could not load ${path} (${response.status}).`);
  return response.json();
}

async function loadWorld() {
  const manifest = await fetchJSON("levels/world.json");
  if (!Array.isArray(manifest) || !manifest.length) fail("levels/world.json must be a non-empty array.");

  const entries = [];
  for (const entry of manifest) {
    if (!entry || typeof entry.file !== "string") fail("Each manifest entry needs a \"file\".");
    const level = await fetchJSON("levels/" + entry.file);
    validateLevel(level, entry.file);
    const offsetX = Math.round((entry.x ?? 0) / CELL);
    const offsetY = Math.round((entry.y ?? 0) / CELL);
    entries.push({ ...entry, offsetX, offsetY, level });
  }

  // Union of layer names across all maps, first-seen order preserved.
  const layerOrder = [];
  for (const { level } of entries) {
    for (const name of level.layerOrder) {
      if (!layerOrder.includes(name)) layerOrder.push(name);
    }
  }

  let width = 0;
  let height = 0;
  for (const { offsetX, offsetY, level } of entries) {
    width = Math.max(width, offsetX + level.width);
    height = Math.max(height, offsetY + level.height);
  }

  world.width = width;
  world.height = height;
  world.pixelWidth = width * CELL;
  world.pixelHeight = height * CELL;
  world.layerOrder = layerOrder;
  world.maps = entries.map((entry) => ({
    x: entry.offsetX * CELL,
    y: entry.offsetY * CELL,
    w: entry.level.width * CELL,
    h: entry.level.height * CELL,
    title: entry.level.title || "",
    dark: entry.dark === true,
  }));

  const cells = width * height;
  for (const name of layerOrder) {
    world.layers.set(name, { data: new Int32Array(cells), rot: new Uint8Array(cells) });
  }

  // Stamp each map into the world (later manifest entries draw on top).
  for (const { offsetX, offsetY, level } of entries) {
    for (const name of level.layerOrder) {
      const target = world.layers.get(name);
      for (let y = 0; y < level.height; y++) {
        const from = y * level.width;
        const to = (offsetY + y) * width + offsetX;
        target.data.set(level.layers[name].slice(from, from + level.width), to);
        if (level.rotations && level.rotations[name]) {
          target.rot.set(level.rotations[name].slice(from, from + level.width), to);
        }
      }
    }
  }

  loadItems(entries);
  loadPlates(entries);
  buildCollision(entries);
  world.chessboards = detectChessboards();

  // Chessboard mechanics are bound to the level titled "Chessboard": interior
  // cells are the map rect minus its 1-cell wall ring.
  const chessMap = world.maps.find((map) => map.title === "Chessboard");
  chessCells = chessMap
    ? { x0: chessMap.x / CELL + 1, y0: chessMap.y / CELL + 1,
        x1: (chessMap.x + chessMap.w) / CELL - 1,
        y1: (chessMap.y + chessMap.h) / CELL - 1 }
    : null;
}

function loadItems(entries) {
  world.items = [];
  entries.forEach(({ offsetX, offsetY, level }, levelIndex) => {
    for (const item of level.items ?? []) {
      world.items.push({
        key: levelIndex + ":" + (item.id ?? item.x + "," + item.y),
        level: levelIndex,
        x: offsetX + item.x,
        y: offsetY + item.y,
        tile: item.tile,
        weight: item.weight ?? 1,
        passive: item.passive,
      });
    }
  });
}

function loadPlates(entries) {
  world.plates = [];
  entries.forEach(({ offsetX, offsetY, level }, levelIndex) => {
    for (const plate of level.plates ?? []) {
      const action = plate.action;
      const entry = {
        key: levelIndex + ":" + (plate.id ?? plate.x + "," + plate.y),
        level: levelIndex,
        x: offsetX + plate.x,
        y: offsetY + plate.y,
        mode: plate.mode,
        minWeight: plate.minWeight ?? 1,
        active: false,
        pressed: false,
        used: false,
        action: {
          type: action.type,
          layer: action.layer,
          x: offsetX + action.x,
          y: offsetY + action.y,
          w: action.w,
          h: action.h,
          dx: action.type === "move" ? action.dx : 0,
          dy: action.type === "move" ? action.dy : 0,
          tile: action.type === "fill" ? action.tile : 0,
          rotation: action.type === "fill" ? action.rotation : 0,
        },
        snapshots: [],
      };
      const layer = world.layers.get(action.layer);
      if (!layer) continue;
      const { x, y, w, h } = entry.action;
      entry.snapshots.push(captureRect(layer, x, y, w, h));
      if (entry.action.type === "move") {
        entry.snapshots.push(captureRect(layer, x + entry.action.dx, y + entry.action.dy, w, h));
      }
      world.plates.push(entry);
    }
  });
}

function rebuildSolid() {
  // A cell is walkable when it holds at least one tile and none of its tiles
  // are solid. Empty cells (void between maps) and out-of-world cells block.
  const { width, height } = world;
  const solid = world.solid || new Uint8Array(width * height);
  for (let i = 0; i < solid.length; i++) {
    let hasTile = false;
    let blocked = false;
    for (const name of world.layerOrder) {
      const id = world.layers.get(name).data[i];
      if (id === 0) continue;
      hasTile = true;
      if (isSolid(id)) {
        blocked = true;
        break;
      }
    }
    solid[i] = hasTile && !blocked ? 0 : 1;
  }
  world.solid = solid;
}

function buildCollision(entries) {
  rebuildSolid();

  // Spawn: explicit manifest pixel coords (player top-left) > first walkable
  // cell with painted ground > any walkable cell > world center.
  const explicit = entries.find((entry) => Array.isArray(entry.spawn));
  if (explicit) {
    world.spawn = { x: explicit.spawn[0], y: explicit.spawn[1] };
  } else {
    world.spawn = findFallbackSpawn();
  }
}

function findFallbackSpawn() {
  const ground = world.layers.get("Ground") || world.layers.get(world.layerOrder[0]);
  for (let i = 0; i < world.solid.length; i++) {
    if (world.solid[i] === 0 && ground.data[i] !== 0) {
      return { x: (i % world.width) * CELL + (CELL - PLAYER_W) / 2,
               y: Math.floor(i / world.width) * CELL + (CELL - PLAYER_H) / 2 };
    }
  }
  for (let i = 0; i < world.solid.length; i++) {
    if (world.solid[i] === 0) {
      return { x: (i % world.width) * CELL + (CELL - PLAYER_W) / 2,
               y: Math.floor(i / world.width) * CELL + (CELL - PLAYER_H) / 2 };
    }
  }
  return { x: world.pixelWidth / 2, y: world.pixelHeight / 2 };
}

// ---------------------------------------------------------------- collision

function isSolidAt(px, py) {
  const cx = Math.floor(px / CELL);
  const cy = Math.floor(py / CELL);
  if (cx < 0 || cy < 0 || cx >= world.width || cy >= world.height) return true;
  if (world.solid[cy * world.width + cx] === 0) return false;
  // Claimed level: interior walls no longer block — but only inside that
  // level's rect, minus its border ring, so other levels are untouched and
  // the player can never leave through the outer walls.
  if (ghostRect
      && cx > ghostRect.x0 && cx < ghostRect.x1 - 1
      && cy > ghostRect.y0 && cy < ghostRect.y1 - 1) return false;
  return true;
}

function boxBlocked(x, y) {
  const right = x + PLAYER_W - 0.001;
  const bottom = y + PLAYER_H - 0.001;
  return isSolidAt(x, y) || isSolidAt(right, y)
      || isSolidAt(x, bottom) || isSolidAt(right, bottom)
      || itemBlocksAt(x, y) || itemBlocksAt(right, y)
      || itemBlocksAt(x, bottom) || itemBlocksAt(right, bottom);
}

function movePlayer(dx, dy) {
  if (dx !== 0) {
    const next = player.x + dx;
    if (!boxBlocked(next, player.y)) player.x = next;
  }
  if (dy !== 0) {
    const next = player.y + dy;
    if (!boxBlocked(player.x, next)) player.y = next;
  }
}

// ---------------------------------------------------------------- items

function itemAtCell(cx, cy) {
  return world.items.find((item) => item.x === cx && item.y === cy) || null;
}

function itemBlocksAt(px, py) {
  const cx = Math.floor(px / CELL);
  const cy = Math.floor(py / CELL);
  const item = itemAtCell(cx, cy);
  // Passive prizes don't block: you walk into them and they're absorbed.
  return item !== null && !item.passive;
}

function playerCell() {
  return {
    x: Math.floor((player.x + PLAYER_W / 2) / CELL),
    y: Math.floor((player.y + PLAYER_H / 2) / CELL),
  };
}

function facingCell() {
  const cell = playerCell();
  const dirs = { left: [-1, 0], right: [1, 0], up: [0, -1], down: [0, 1] };
  const [dx, dy] = dirs[anim.facing] || [0, 1];
  return { x: cell.x + dx, y: cell.y + dy };
}

function canPlaceItemAt(cx, cy) {
  if (!Number.isInteger(cx) || !Number.isInteger(cy)
      || cx < 0 || cy < 0 || cx >= world.width || cy >= world.height) {
    return false;
  }
  if (world.solid[cy * world.width + cx] === 1) return false;
  return itemAtCell(cx, cy) === null;
}

function updateHudCarry() {
  const el = document.getElementById("carry");
  if (!el) return;
  const passives = [...playerPassives].map((key) => PASSIVE_LABELS[key] ?? key).join(", ");
  if (!heldItem) {
    el.textContent = passives ? `Hands empty · Passive: ${passives}` : "Hands empty";
    delete el.dataset.item;
    return;
  }
  const tile = tiles.get(heldItem.tile);
  el.textContent = `Holding ${tile?.name ?? "item"} · weight ${heldItem.weight}`;
  el.dataset.item = String(heldItem.tile);
}

function pickUpItem(item) {
  world.items = world.items.filter((entry) => entry !== item);
  heldItem = item;
  hudItemFlash = 1;
  updateHudCarry();
}

function placeHeldItem() {
  if (!heldItem) return;
  const cell = facingCell();
  if (!canPlaceItemAt(cell.x, cell.y)) return;
  heldItem.x = cell.x;
  heldItem.y = cell.y;
  world.items.push(heldItem);
  heldItem = null;
  hudItemFlash = 1;
  updateHudCarry();
}

function dropHeldItemAtPlayer() {
  if (!heldItem) return;
  const cell = playerCell();
  if (canPlaceItemAt(cell.x, cell.y)) {
    heldItem.x = cell.x;
    heldItem.y = cell.y;
    world.items.push(heldItem);
  }
  heldItem = null;
  hudItemFlash = 1;
  updateHudCarry();
}

function interactItem() {
  if (heldItem) {
    placeHeldItem();
    return;
  }
  const cell = facingCell();
  const item = itemAtCell(cell.x, cell.y) || itemAtCell(playerCell().x, playerCell().y);
  if (!item) return;
  if (item.passive) {
    grantPassive(item);
    return;
  }
  pickUpItem(item);
}

// Shared by the E-use and the touch pickup of passive items: absorb the
// prize, grant its effect, then claim the level it sits in.
function grantPassive(item) {
  world.items = world.items.filter((entry) => entry !== item);
  playerPassives.add(item.passive);
  hudItemFlash = 1;
  updateHudCarry();
  claimLevel();
}

// Claim the level the player is standing in: darkness lifts immediately, the
// bloom animation starts, and this level's interior walls become passable.
// Scoped to the level's own rect — other levels' collision is never touched,
// and the border ring keeps the player inside.
function claimLevel() {
  const index = levelIndexAt(player.x + PLAYER_W / 2, player.y + PLAYER_H / 2);
  if (index === -1) return;
  const map = world.maps[index];
  map.dark = false;
  ghostRect = {
    x0: Math.round(map.x / CELL),
    y0: Math.round(map.y / CELL),
    x1: Math.round((map.x + map.w) / CELL),
    y1: Math.round((map.y + map.h) / CELL),
  };
  rayCache = null; // walls changed — recast any torch rays
  if (revealT < 0) revealT = 0;
}

// Passive prizes are collected by walking into them.
function updatePassivePickup() {
  if (!world.items.some((item) => item.passive)) return;
  const x0 = player.x, y0 = player.y;
  const x1 = player.x + PLAYER_W, y1 = player.y + PLAYER_H;
  for (const item of world.items) {
    if (!item.passive) continue;
    const ix = item.x * CELL, iy = item.y * CELL;
    if (x1 > ix && x0 < ix + CELL && y1 > iy && y0 < iy + CELL) {
      grantPassive(item);
      return;
    }
  }
}

// ------------------------------------------------------ chessboard puzzle

function cellInsideChessBoard(cx, cy) {
  return chessCells !== null
    && cx >= chessCells.x0 && cx < chessCells.x1
    && cy >= chessCells.y0 && cy < chessCells.y1;
}

// Square (0..7, 0..7) containing a board cell, and its center cell.
function chessSquareOf(cx, cy) {
  return { x: Math.floor((cx - chessCells.x0) / 3), y: Math.floor((cy - chessCells.y0) / 3) };
}

function chessSquareCenter(square) {
  return { x: chessCells.x0 + square.x * 3 + 1, y: chessCells.y0 + square.y * 3 + 1 };
}

// Arm the puzzle on the first step onto the board (passive required).
function updateChess() {
  if (chessMode === "done" || !chessCells) return;
  if (!playerPassives.has("turquoise-glow")) {
    chessMode = "off";
    chessTrail = [];
    return;
  }
  if (chessMode !== "active") {
    const cell = playerCell();
    if (cellInsideChessBoard(cell.x, cell.y)) {
      chessMode = "active";
      chessTrail = [chessSquareOf(cell.x, cell.y)];
    }
  }
}

// E on the board: append the square under the player when it is a knight's
// move (2x1 squares) from the path's end; any other press resets the path to
// the entry square. Reaching the destination opens the right-hand door.
// Returns true when the press was consumed by the chessboard.
function tryActivateChessSquare() {
  if (chessMode !== "active" || !chessCells) return false;
  const cell = playerCell();
  if (!cellInsideChessBoard(cell.x, cell.y)) return false;
  const square = chessSquareOf(cell.x, cell.y);
  const end = chessTrail[chessTrail.length - 1];
  if (square.x === end.x && square.y === end.y) return true;
  const dx = Math.abs(square.x - end.x);
  const dy = Math.abs(square.y - end.y);
  if ((dx === 2 && dy === 1) || (dx === 1 && dy === 2)) {
    chessTrail.push(square);
    if (square.x === CHESS_DEST.x && square.y === CHESS_DEST.y) openChessDoor();
  } else {
    chessTrail = [chessTrail[0]];
  }
  return true;
}

// The destination square is reached: knock out the right wall (two cells
// beside the destination) so the next level can connect later.
function openChessDoor() {
  if (!chessCells) return;
  const ground = world.layers.get("Ground");
  if (!ground) return;
  const wallX = chessCells.x0 + CHESS_DEST.x * 3 + 3;
  const doorY = chessCells.y0 + CHESS_DEST.y * 3 + 1;
  fillLayerRect(ground, wallX, doorY, 1, 2, 2, 0);
  rebuildSolid();
  rayCache = null; // walls changed — recast any torch rays
  chessMode = "done";
}

// ------------------------------------------------------------- chessboards

// A chessboard is any maximal checkerboard rectangle painted on the Ground
// layer with two different walkable tiles (the demo room uses light/dark
// stone). No extra JSON fields are needed: the level format stays unchanged.
function detectChessboards() {
  const ground = world.layers.get("Ground") || world.layers.get(world.layerOrder[0]);
  if (!ground) return [];
  const { width: W, height: H } = world;
  const data = ground.data;
  const boards = [];
  const contains = (outer, inner) => inner.x >= outer.x && inner.y >= outer.y
    && inner.x + inner.w <= outer.x + outer.w
    && inner.y + inner.h <= outer.y + outer.h;

  for (let y = 0; y < H - 1; y++) {
    for (let x = 0; x < W - 1; x++) {
      const i = y * W + x;
      const a = data[i];
      const b = data[i + 1];
      if (!a || !b || a === b) continue;
      if (data[i + W] !== b || data[i + W + 1] !== a) continue;
      if (isSolid(a) || isSolid(b) || isHazard(a) || isHazard(b)) continue;

      let w = 0;
      while (x + w < W && data[i + w] === ((w & 1) ? b : a)) w++;
      if (w < 4) continue;

      let h = 0;
      grow: while (y + h < H) {
        for (let dx = 0; dx < w; dx++) {
          const expected = ((dx + h) & 1) ? b : a;
          if (data[(y + h) * W + x + dx] !== expected) break grow;
        }
        h++;
      }
      if (h < 4) continue;

      const rect = { x, y, w, h };
      if (boards.some((board) => contains(board, rect))) continue;
      for (let j = boards.length - 1; j >= 0; j--) {
        if (contains(rect, boards[j])) boards.splice(j, 1);
      }
      boards.push(rect);
    }
  }
  return boards;
}

function chessboardAtCell(cx, cy) {
  return world.chessboards.find((board) => cx >= board.x && cx < board.x + board.w
    && cy >= board.y && cy < board.y + board.h) || null;
}

function playerChessboard() {
  const cell = playerCell();
  return chessboardAtCell(cell.x, cell.y);
}

// Eight exact knight moves. WASD and the arrows each provide one of the two
// L orientations for every compass direction, so all eight jumps are reachable
// with the keys the game already uses.
const KNIGHT_MOVES = {
  w: [-1, -2],
  arrowup: [1, -2],
  d: [2, -1],
  arrowright: [2, 1],
  s: [1, 2],
  arrowdown: [-1, 2],
  a: [-2, 1],
  arrowleft: [-2, -1],
};

function canKnightLand(cx, cy) {
  if (cx < 0 || cy < 0 || cx >= world.width || cy >= world.height) return false;
  if (world.solid[cy * world.width + cx] === 1) return false;
  return itemAtCell(cx, cy) === null;
}

function knightDestinations() {
  if (!playerChessboard()) return [];
  const cell = playerCell();
  const out = [];
  for (const [key, [dx, dy]] of Object.entries(KNIGHT_MOVES)) {
    const x = cell.x + dx;
    const y = cell.y + dy;
    if (canKnightLand(x, y)) out.push({ key, x, y });
  }
  return out;
}

function jumpKnight(key) {
  if (!playerChessboard()) return false;
  const move = KNIGHT_MOVES[key];
  if (!move) return false;
  const cell = playerCell();
  const x = cell.x + move[0];
  const y = cell.y + move[1];
  if (!canKnightLand(x, y)) return false;
  player.x = x * CELL + (CELL - PLAYER_W) / 2;
  player.y = y * CELL + (CELL - PLAYER_H) / 2;
  player.vx = 0;
  player.vy = 0;
  if (Math.abs(move[0]) > Math.abs(move[1])) {
    anim.facing = move[0] < 0 ? "left" : "right";
  } else {
    anim.facing = move[1] < 0 ? "up" : "down";
  }
  updatePlates();
  return true;
}

// ------------------------------------------------------------ pressure plates

function captureRect(layer, x, y, w, h) {
  const data = new Int32Array(w * h);
  const rot = new Uint8Array(w * h);
  for (let row = 0; row < h; row++) {
    const from = (y + row) * world.width + x;
    data.set(layer.data.subarray(from, from + w), row * w);
    rot.set(layer.rot.subarray(from, from + w), row * w);
  }
  return { x, y, w, h, data, rot };
}

function restoreRect(layer, snapshot) {
  for (let row = 0; row < snapshot.h; row++) {
    const to = (snapshot.y + row) * world.width + snapshot.x;
    const from = row * snapshot.w;
    layer.data.set(snapshot.data.subarray(from, from + snapshot.w), to);
    layer.rot.set(snapshot.rot.subarray(from, from + snapshot.w), to);
  }
}

function writeRect(layer, x, y, w, h, data, rot) {
  for (let row = 0; row < h; row++) {
    const to = (y + row) * world.width + x;
    const from = row * w;
    layer.data.set(data.subarray(from, from + w), to);
    layer.rot.set(rot.subarray(from, from + w), to);
  }
}

function fillLayerRect(layer, x, y, w, h, tile, rotation) {
  for (let row = 0; row < h; row++) {
    const to = (y + row) * world.width + x;
    layer.data.fill(tile, to, to + w);
    layer.rot.fill(rotation, to, to + w);
  }
}

// Return the layer to its saved state, then apply the action if active.
// Every activation starts from the baseline, so toggle/hold can be reversed
// without accumulating edits.
function applyPlateState(plate, active) {
  if (plate.active === active) return false;
  plate.active = active;
  const layer = world.layers.get(plate.action.layer);
  if (!layer) return false;
  for (const snapshot of plate.snapshots) restoreRect(layer, snapshot);
  if (active) {
    const { type, x, y, w, h, dx, dy, tile, rotation } = plate.action;
    if (type === "move") {
      const source = captureRect(layer, x, y, w, h);
      fillLayerRect(layer, x, y, w, h, 0, 0);
      writeRect(layer, x + dx, y + dy, w, h, source.data, source.rot);
    } else if (type === "clear") {
      fillLayerRect(layer, x, y, w, h, 0, 0);
    } else if (type === "fill") {
      fillLayerRect(layer, x, y, w, h, tile, rotation);
    }
  }
  return true;
}

function plateTouchesPlayer(plate) {
  const left = plate.x * CELL;
  const top = plate.y * CELL;
  return player.x < left + CELL && player.x + PLAYER_W > left
      && player.y < top + CELL && player.y + PLAYER_H > top;
}

function plateWeight(plate) {
  let weight = 0;
  if (plateTouchesPlayer(plate)) {
    weight += PLAYER_WEIGHT;
    if (heldItem) weight += heldItem.weight;
  }
  for (const item of world.items) {
    if (item.x === plate.x && item.y === plate.y) weight += item.weight;
  }
  return weight;
}

function updatePlates() {
  let changed = false;
  for (const plate of world.plates) {
    const pressed = plateWeight(plate) >= plate.minWeight;
    if (pressed === plate.pressed) continue;
    plate.pressed = pressed;
    if (pressed) {
      if (plate.mode === "once") {
        if (plate.used) continue;
        plate.used = true;
        changed = applyPlateState(plate, true) || changed;
      } else if (plate.mode === "toggle") {
        changed = applyPlateState(plate, !plate.active) || changed;
      } else {
        changed = applyPlateState(plate, true) || changed;
      }
    } else if (plate.mode === "hold") {
      changed = applyPlateState(plate, false) || changed;
    }
  }
  if (changed) collisionDirty = true;
  if (collisionDirty) {
    rebuildSolid();
    collisionDirty = false;
  }
}

// ------------------------------------------------------------- hazards

// First hazard tile id in a cell (any layer), or 0.
function hazardTileAt(cx, cy) {
  if (cx < 0 || cy < 0 || cx >= world.width || cy >= world.height) return 0;
  const i = cy * world.width + cx;
  for (const name of world.layerOrder) {
    const id = world.layers.get(name).data[i];
    if (id && isHazard(id)) return id;
  }
  return 0;
}

function isHazardCell(cx, cy) {
  return hazardTileAt(cx, cy) !== 0;
}

// Returns the closest hazard cell touching the player's box, or null.
// Floor spikes (non-solid) trigger only when the box actually enters their
// cell, so walking past in the next cell is always safe. Solid hazard tiles
// (wall-mounted spikes) keep a small margin so bumping into them counts.
function hazardAtPlayer() {
  const eps = 0.001;
  const pcx = player.x + PLAYER_W / 2;
  const pcy = player.y + PLAYER_H / 2;
  const nearest = (l, t, r, b, solidOnly) => {
    const x0 = Math.floor(l / CELL), y0 = Math.floor(t / CELL);
    const x1 = Math.floor(r / CELL), y1 = Math.floor(b / CELL);
    let best = null, bestDist = Infinity;
    for (let cy = y0; cy <= y1; cy++) {
      for (let cx = x0; cx <= x1; cx++) {
        const id = hazardTileAt(cx, cy);
        if (!id) continue;
        if (solidOnly && !isSolid(id)) continue;
        const dx = pcx - (cx * CELL + CELL / 2);
        const dy = pcy - (cy * CELL + CELL / 2);
        const dist = dx * dx + dy * dy;
        if (dist < bestDist) {
          bestDist = dist;
          best = { cx, cy };
        }
      }
    }
    return best;
  };
  // Exact box first: non-solid floor spikes must be stepped into.
  const hit = nearest(player.x, player.y,
    player.x + PLAYER_W - eps, player.y + PLAYER_H - eps, false);
  if (hit) return hit;
  // Then the margin box, solid hazard tiles only (wall spikes on bump).
  return nearest(player.x - HAZARD_MARGIN, player.y - HAZARD_MARGIN,
    player.x + PLAYER_W - eps + HAZARD_MARGIN,
    player.y + PLAYER_H - eps + HAZARD_MARGIN, true);
}

function knockbackFrom(source) {
  const pcx = player.x + PLAYER_W / 2;
  const pcy = player.y + PLAYER_H / 2;
  let dx = pcx - (source.cx * CELL + CELL / 2);
  let dy = pcy - (source.cy * CELL + CELL / 2);
  let len = Math.hypot(dx, dy);
  if (len < 0.001) {
    if (Math.hypot(player.vx, player.vy) > 1) {
      dx = -player.vx;
      dy = -player.vy;
    } else {
      const dirs = { left: [-1, 0], right: [1, 0], up: [0, -1], down: [0, 1] };
      [dx, dy] = dirs[anim.facing] || [0, 1];
    }
    len = Math.hypot(dx, dy) || 1;
  }
  movePlayer((dx / len) * KNOCKBACK_DIST, (dy / len) * KNOCKBACK_DIST);
}

function updateHudHealth() {
  const el = document.getElementById("health");
  if (!el) return;
  el.replaceChildren();
  for (let i = 0; i < MAX_HEALTH; i++) {
    const heart = document.createElement("span");
    heart.textContent = i < health.current ? "♥" : "♡";
    if (i >= health.current) heart.className = "lost";
    el.append(heart);
  }
  el.setAttribute("aria-label", `Health: ${health.current} of ${MAX_HEALTH}`);
  el.dataset.health = String(health.current);
}

function hurtPlayer(source) {
  if (health.invuln > 0) return;
  health.current = Math.max(0, health.current - 1);
  health.invuln = DAMAGE_INVULN;
  health.flash = DAMAGE_FLASH;
  if (health.current <= 0) {
    dropHeldItemAtPlayer();
    player.x = world.spawn.x;
    player.y = world.spawn.y;
    player.vx = 0;
    player.vy = 0;
    health.current = MAX_HEALTH;
    health.invuln = 1.5;
    anim.facing = "down";
    // An unfinished puzzle restarts on re-entry; a solved one stays solved.
    if (chessMode === "active") {
      chessMode = "off";
      chessTrail = [];
    }
  } else {
    knockbackFrom(source);
  }
  updateHudHealth();
}

function updateHazards(dt) {
  if (health.invuln > 0) health.invuln = Math.max(0, health.invuln - dt);
  if (health.flash > 0) health.flash = Math.max(0, health.flash - dt);
  if (health.invuln > 0) return;
  const hazard = hazardAtPlayer();
  if (hazard) hurtPlayer(hazard);
}

// ---------------------------------------------------------------- character

// Preload walk (9 frames) and idle (2 frames) for all four directions.
async function loadCharacter() {
  const dirs = ["down", "up", "left", "right"];
  const counts = { walk: 9, idle: 2 };
  const jobs = [];
  for (const [name, count] of Object.entries(counts)) {
    for (const dir of dirs) {
      const frames = [];
      anims[name][dir] = frames;
      for (let i = 1; i <= count; i++) {
        const img = new Image();
        img.src = `${CHARACTER_DIR}/${name}/${dir}/${i}.png`;
        frames.push(img);
        jobs.push(img.decode().catch(() => {
          throw Error(`Could not load character frame ${img.src}`);
        }));
      }
    }
  }
  await Promise.all(jobs);
}

// Frame to draw this tick: walking cycle while moving, idle sway otherwise.
function currentSprite() {
  const set = (anim.moving ? anims.walk : anims.idle)[anim.facing];
  const fps = anim.moving ? WALK_FPS : IDLE_FPS;
  return set[Math.floor(anim.time * fps) % set.length];
}

// ---------------------------------------------------------------- rendering

function drawTile(tile, x, y, rotation) {
  const [sx, sy, sw, sh] = tile.rect;
  if (!rotation) {
    ctx.drawImage(sheet, sx, sy, sw, sh, x, y, CELL, CELL);
    return;
  }
  ctx.save();
  ctx.translate(x + CELL / 2, y + CELL / 2);
  ctx.rotate(rotation * Math.PI / 2);
  ctx.drawImage(sheet, sx, sy, sw, sh, -CELL / 2, -CELL / 2, CELL, CELL);
  ctx.restore();
}

function drawLayerRange(layer, x0, y0, x1, y1) {
  for (let cy = y0; cy <= y1; cy++) {
    const row = cy * world.width;
    for (let cx = x0; cx <= x1; cx++) {
      const i = row + cx;
      const id = layer.data[i];
      if (!id) continue;
      const tile = tiles.get(id);
      if (tile) drawTile(tile, cx * CELL, cy * CELL, layer.rot[i]);
    }
  }
}

function drawItems(x0, y0, x1, y1) {
  for (const item of world.items) {
    if (item.x < x0 || item.x > x1 || item.y < y0 || item.y > y1) continue;
    let id = item.tile;
    if (ORB_ANIM_FRAMES.includes(id)) {
      id = ORB_ANIM_FRAMES[Math.floor(anim.time * 6) % ORB_ANIM_FRAMES.length];
    }
    const tile = tiles.get(id);
    if (tile) drawTile(tile, item.x * CELL, item.y * CELL, 0);
  }
}

// Legal knight jumps glow on the board while the player is standing on it.
function drawKnightMoves(x0, y0, x1, y1) {
  const destinations = knightDestinations();
  if (!destinations.length) return;
  ctx.save();
  ctx.lineWidth = 1;
  for (const { x, y } of destinations) {
    if (x < x0 || x > x1 || y < y0 || y > y1) continue;
    const px = x * CELL;
    const py = y * CELL;
    ctx.fillStyle = "rgba(255, 207, 110, 0.16)";
    ctx.fillRect(px + 1, py + 1, CELL - 2, CELL - 2);
    ctx.strokeStyle = "rgba(255, 207, 110, 0.75)";
    ctx.setLineDash([3, 2]);
    ctx.strokeRect(px + 2.5, py + 2.5, CELL - 5, CELL - 5);
    ctx.setLineDash([]);
    ctx.fillStyle = "rgba(255, 226, 145, 0.95)";
    ctx.beginPath();
    ctx.arc(px + CELL / 2, py + CELL / 2, 2.2, 0, Math.PI * 2);
    ctx.fill();
  }
  ctx.restore();
}

// Ancient glowing path over the board (under the player): breathing halos,
// etched double borders, and a pulsing destination seal with corner ticks.
function drawChessTrail(x0, y0, x1, y1) {
  if (!chessCells || !chessTrail.length) return;
  const inView = (cx, cy) => cx + 2 >= x0 && cx <= x1 && cy + 2 >= y0 && cy <= y1;
  const breathe = 0.7 + 0.3 * Math.sin(anim.time * 1.6);
  ctx.save();

  // Soft bloom halos under every glowing square.
  ctx.globalCompositeOperation = "lighter";
  for (const square of chessTrail) {
    const cx = chessCells.x0 + square.x * 3;
    const cy = chessCells.y0 + square.y * 3;
    if (!inView(cx, cy)) continue;
    const mx = (cx + 1) * CELL, my = (cy + 1) * CELL;
    const halo = ctx.createRadialGradient(mx, my, 6, mx, my, 44);
    halo.addColorStop(0, `rgba(64,224,208,${(0.34 * breathe).toFixed(3)})`);
    halo.addColorStop(0.55, `rgba(64,224,208,${(0.12 * breathe).toFixed(3)})`);
    halo.addColorStop(1, "rgba(64,224,208,0)");
    ctx.fillStyle = halo;
    ctx.fillRect(mx - 46, my - 46, 92, 92);
  }
  if (chessMode === "active") {
    const cx = chessCells.x0 + CHESS_DEST.x * 3;
    const cy = chessCells.y0 + CHESS_DEST.y * 3;
    if (inView(cx, cy)) {
      const mx = (cx + 1) * CELL, my = (cy + 1) * CELL;
      const pulse = 0.55 + 0.45 * Math.sin(anim.time * 3);
      const halo = ctx.createRadialGradient(mx, my, 6, mx, my, 52);
      halo.addColorStop(0, `rgba(64,224,208,${(0.4 * pulse).toFixed(3)})`);
      halo.addColorStop(1, "rgba(64,224,208,0)");
      ctx.fillStyle = halo;
      ctx.fillRect(mx - 54, my - 54, 108, 108);
    }
  }
  ctx.globalCompositeOperation = "source-over";

  // Etched fill + double border on each path square.
  for (const square of chessTrail) {
    const cx = chessCells.x0 + square.x * 3;
    const cy = chessCells.y0 + square.y * 3;
    if (!inView(cx, cy)) continue;
    const px = cx * CELL, py = cy * CELL;
    ctx.fillStyle = `rgba(64,224,208,${(0.13 + 0.07 * breathe).toFixed(3)})`;
    ctx.fillRect(px, py, CELL * 3, CELL * 3);
    ctx.strokeStyle = `rgba(64,224,208,${(0.55 + 0.3 * breathe).toFixed(3)})`;
    ctx.lineWidth = 1.5;
    ctx.strokeRect(px + 1, py + 1, CELL * 3 - 2, CELL * 3 - 2);
    ctx.strokeStyle = "rgba(180,255,240,0.28)";
    ctx.lineWidth = 1;
    ctx.strokeRect(px + 3.5, py + 3.5, CELL * 3 - 7, CELL * 3 - 7);
  }

  // Destination seal: dashed ring + corner ticks, pulsing while active.
  if (chessMode === "active") {
    const cx = chessCells.x0 + CHESS_DEST.x * 3;
    const cy = chessCells.y0 + CHESS_DEST.y * 3;
    if (inView(cx, cy)) {
      const px = cx * CELL, py = cy * CELL;
      const alpha = (0.6 + 0.35 * Math.sin(anim.time * 3)).toFixed(3);
      ctx.strokeStyle = `rgba(64,224,208,${alpha})`;
      ctx.lineWidth = 2;
      ctx.setLineDash([6, 3]);
      ctx.strokeRect(px + 2, py + 2, CELL * 3 - 4, CELL * 3 - 4);
      ctx.setLineDash([]);
      const tick = 7;
      const rx = px + CELL * 3 - 5;
      const by = py + CELL * 3 - 5;
      ctx.strokeStyle = `rgba(180,255,240,${alpha})`;
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.moveTo(px + 5, py + 5 + tick); ctx.lineTo(px + 5, py + 5); ctx.lineTo(px + 5 + tick, py + 5);
      ctx.moveTo(rx - tick, py + 5); ctx.lineTo(rx, py + 5); ctx.lineTo(rx, py + 5 + tick);
      ctx.moveTo(px + 5, by - tick); ctx.lineTo(px + 5, by); ctx.lineTo(px + 5 + tick, by);
      ctx.moveTo(rx - tick, by); ctx.lineTo(rx, by); ctx.lineTo(rx, by - tick);
      ctx.stroke();
    }
  }
  ctx.restore();
}

// Sealed stone door on the right wall — visible (with the passive) long before
// the puzzle opens it; the seam brightens as the path grows.
function drawChessDoor(x0, y0, x1, y1) {
  if (!chessCells || chessMode === "done") return;
  if (!playerPassives.has("turquoise-glow")) return;
  const wallX = chessCells.x0 + CHESS_DEST.x * 3 + 3;
  const doorY = chessCells.y0 + CHESS_DEST.y * 3 + 1;
  if (wallX < x0 || wallX > x1 || doorY < y0 || doorY + 1 > y1) return;
  const px = wallX * CELL, py = doorY * CELL;
  const w = CELL, h = CELL * 2;
  const progress = Math.min(1, Math.max(0, (chessTrail.length - 1) / 5));
  const breathe = 0.65 + 0.35 * Math.sin(anim.time * 2);
  const glow = chessMode === "active"
    ? (0.4 + 0.5 * progress) * breathe
    : 0.3 + 0.25 * progress;
  ctx.save();

  // Stone slab, darker than the wall it covers.
  ctx.fillStyle = "rgba(10,18,20,0.78)";
  ctx.fillRect(px, py, w, h);
  // Frame + two ancient bands.
  ctx.strokeStyle = "rgba(140,170,170,0.4)";
  ctx.lineWidth = 1;
  ctx.strokeRect(px + 0.5, py + 0.5, w - 1, h - 1);
  ctx.strokeStyle = "rgba(140,170,170,0.3)";
  ctx.beginPath();
  ctx.moveTo(px + 3, py + h / 3); ctx.lineTo(px + w - 3, py + h / 3);
  ctx.moveTo(px + 3, py + (2 * h) / 3); ctx.lineTo(px + w - 3, py + (2 * h) / 3);
  ctx.stroke();

  // Glowing seam down the middle + halo (bloom pass).
  ctx.globalCompositeOperation = "lighter";
  const seam = ctx.createLinearGradient(px + w / 2, py, px + w / 2, py + h);
  seam.addColorStop(0, "rgba(64,224,208,0)");
  seam.addColorStop(0.5, `rgba(64,224,208,${glow.toFixed(3)})`);
  seam.addColorStop(1, "rgba(64,224,208,0)");
  ctx.strokeStyle = seam;
  ctx.lineWidth = 2;
  ctx.beginPath();
  ctx.moveTo(px + w / 2, py + 2);
  ctx.lineTo(px + w / 2, py + h - 2);
  ctx.stroke();
  const halo = ctx.createRadialGradient(px + w / 2, py + h / 2, 4, px + w / 2, py + h / 2, h);
  halo.addColorStop(0, `rgba(64,224,208,${(glow * 0.45).toFixed(3)})`);
  halo.addColorStop(1, "rgba(64,224,208,0)");
  ctx.fillStyle = halo;
  ctx.fillRect(px - w / 2, py - h / 2, w * 2, h * 2);
  ctx.restore();
}

// Knight piece sign on the wall beside the entrance — shown once the player
// holds the turquoise-glow passive, hinting at how the board must be crossed.
function drawChessSign(x0, y0, x1, y1) {
  if (!chessCells || !playerPassives.has("turquoise-glow")) return;
  const tile = tiles.get(279); // Chess / White Knight
  if (!tile) return;
  const cx = chessCells.x0 - 1;  // wall column beside the doorway
  const cy = chessCells.y0 + 10; // wall cell above the doorway
  if (cx < x0 || cx > x1 || cy < y0 || cy > y1) return;
  const px = cx * CELL, py = cy * CELL;
  const breathe = 0.7 + 0.3 * Math.sin(anim.time * 2.5);
  ctx.save();
  // Soft bloom halo behind the plate.
  ctx.globalCompositeOperation = "lighter";
  const halo = ctx.createRadialGradient(px + CELL / 2, py + CELL / 2, 3, px + CELL / 2, py + CELL / 2, 30);
  halo.addColorStop(0, `rgba(64,224,208,${(0.3 * breathe).toFixed(3)})`);
  halo.addColorStop(1, "rgba(64,224,208,0)");
  ctx.fillStyle = halo;
  ctx.fillRect(px - 16, py - 16, CELL + 32, CELL + 32);
  ctx.globalCompositeOperation = "source-over";
  ctx.fillStyle = `rgba(64,224,208,${(0.13 + 0.07 * breathe).toFixed(3)})`;
  ctx.fillRect(px + 1, py + 1, CELL - 2, CELL - 2);
  ctx.strokeStyle = `rgba(64,224,208,${(0.5 + 0.3 * breathe).toFixed(3)})`;
  ctx.lineWidth = 1;
  ctx.strokeRect(px + 1.5, py + 1.5, CELL - 3, CELL - 3);
  drawTile(tile, px, py, 0);
  ctx.restore();
}

function drawHeldItem() {
  if (!heldItem) return;
  const tile = tiles.get(heldItem.tile);
  if (!tile) return;
  const bob = Math.sin(anim.time * 6) * 0.8;
  drawTile(tile, player.x + PLAYER_W / 2 - CELL / 2, player.y - CELL + 1 + bob, 0);
}

// Pressure plate markers sit on top of every layer (under darkness): a cool
// outline while idle, warm fill while active.
function drawPlates(x0, y0, x1, y1) {
  for (const plate of world.plates) {
    if (plate.x < x0 || plate.x > x1 || plate.y < y0 || plate.y > y1) continue;
    const x = plate.x * CELL;
    const y = plate.y * CELL;
    ctx.save();
    ctx.fillStyle = plate.active ? "rgba(255, 207, 110, 0.38)" : "rgba(127, 211, 255, 0.16)";
    ctx.fillRect(x + 2, y + 2, CELL - 4, CELL - 4);
    ctx.strokeStyle = plate.active ? "#ffcf6e" : "#7fd3ff";
    ctx.lineWidth = 1;
    ctx.strokeRect(x + 1.5, y + 1.5, CELL - 3, CELL - 3);
    ctx.fillStyle = plate.active ? "#ffcf6e" : "#7fd3ff";
    ctx.fillRect(x + CELL / 2 - 2, y + CELL / 2 - 2, 4, 4);
    ctx.restore();
  }
}

// ------------------------------------------------------- darkness & torch

function toggleTorch() {
  torchLit = !torchLit;
  if (torchLit) lightRadius = 0; // the flood restarts from zero each time
}

function updateTorchLight(dt) {
  if (torchLit && lightRadius < LIGHT_REACH) {
    lightRadius = Math.min(LIGHT_REACH, lightRadius + LIGHT_GROWTH * dt);
  }
}

// ------------------------------------------------------------- fire flicker

// Whole-light intensity: multi-octave sine noise in ~0.71..1.05, so the
// flood breathes like a live flame instead of glowing flat.
function flameIntensity(t) {
  return 0.88
    + 0.08 * Math.sin(t * 11)
    + 0.05 * Math.sin(t * 17 + 1.3)
    + 0.04 * Math.sin(t * 29 + 2.6);
}

// Per-ray tongue: smooth angular harmonics (integer multiples of the angle,
// so the wave is continuous across the 0/2π seam) give slow rolling flame
// licks instead of per-ray sawtooth. Result stays in [0.85, 1.0] — flicker
// can only pull the lit region inward, never past a wall-clamped ray
// distance, so the light can never leak through walls.
function flameRayScale(i, t) {
  const angle = (i / RAY_COUNT) * Math.PI * 2;
  const n = 0.6 * Math.sin(angle * 3 + t * 9) + 0.4 * Math.sin(angle * 5 - t * 7);
  return 0.85 + 0.15 * (0.5 + 0.5 * n);
}

// Trace the flickered light polygon — shared by the mask punch and the fire
// tint so both trace byte-identical geometry.
function traceLightPolygon(c, ox, oy, snapX, snapY, scale, t) {
  const dist = castLightRays(ox, oy, lightRadius);
  c.beginPath();
  c.moveTo((ox - snapX) * scale, (oy - snapY) * scale);
  for (let i = 0; i < RAY_COUNT; i++) {
    const angle = (i / RAY_COUNT) * Math.PI * 2;
    const d = dist[i] * flameRayScale(i, t);
    c.lineTo((ox + Math.cos(angle) * d - snapX) * scale,
             (oy + Math.sin(angle) * d - snapY) * scale);
  }
  c.closePath();
}

function updateEmbers(dt) {
  if (torchLit) {
    emberAcc += EMBER_RATE * dt;
    while (emberAcc >= 1 && embers.length < EMBER_CAP) {
      emberAcc -= 1;
      embers.push({
        x: player.x + PLAYER_W / 2 + (Math.random() - 0.5) * 6,
        y: player.y + PLAYER_H / 2 - 2,
        phase: Math.random() * Math.PI * 2,
        life: 0,
      });
    }
    if (embers.length >= EMBER_CAP) emberAcc = 0;
  } else {
    emberAcc = 0;
  }
  for (let i = embers.length - 1; i >= 0; i--) {
    const e = embers[i];
    e.life += dt;
    if (e.life >= EMBER_LIFE) { embers.splice(i, 1); continue; }
    e.y -= EMBER_RISE * dt;
    e.x += Math.sin(e.life * 6 + e.phase) * 8 * dt;
  }
}

// Indices of dark maps whose rect intersects the given world-space rect —
// every one of them renders its own darkness, wherever the camera looks.
function darkMapsInRect(x0, y0, x1, y1) {
  const out = [];
  for (let i = 0; i < world.maps.length; i++) {
    const m = world.maps[i];
    if (m.dark && m.x < x1 && m.x + m.w > x0 && m.y < y1 && m.y + m.h > y0) {
      out.push(i);
    }
  }
  return out;
}

// Distances of RAY_COUNT rays over 360°, marching RAY_STEP px at a time
// until a solid cell (or the world edge) or maxR. Rays thread through open
// doorways and stop at walls, so the flood spreads through the level but is
// bounded by it. Memoized on origin + reach.
function castLightRays(ox, oy, maxR) {
  if (rayCache && rayCache.ox === ox && rayCache.oy === oy && rayCache.maxR === maxR) {
    return rayCache.dist;
  }
  const dist = new Float32Array(RAY_COUNT);
  for (let i = 0; i < RAY_COUNT; i++) {
    const angle = (i / RAY_COUNT) * Math.PI * 2;
    const dx = Math.cos(angle);
    const dy = Math.sin(angle);
    let d = 0;
    while (d + RAY_STEP <= maxR) {
      d += RAY_STEP;
      if (isSolidAt(ox + dx * d, oy + dy * d)) { d -= RAY_STEP; break; }
    }
    dist[i] = Math.max(0, d);
  }
  rayCache = { ox, oy, maxR, dist };
  return dist;
}

// Screen-space pass run at the end of render(): every dark room visible on
// screen gets its own near-black overlay (a dark room stays dark even when
// you look at it from a neighbouring lit room), with the lit region punched
// out, then an additive warm glow + flame core.
// (snapX/snapY = camera origin snapped to device pixels, scale = zoom * dpr.)
function renderDarkness(snapX, snapY, scale) {
  const px = (player.x + PLAYER_W / 2 - snapX) * scale;
  const py = (player.y + PLAYER_H / 2 - snapY) * scale;

  const viewW = viewport.w / camera.zoom;
  const viewH = viewport.h / camera.zoom;
  const darks = darkMapsInRect(camera.x, camera.y, camera.x + viewW, camera.y + viewH);
  darkOverlayCount = darks.length;

  if (darks.length) {
    if (lightCanvas.width !== canvas.width || lightCanvas.height !== canvas.height) {
      lightCanvas.width = canvas.width;
      lightCanvas.height = canvas.height;
    }
    lightCtx.setTransform(1, 0, 0, 1, 0, 0);
    lightCtx.globalCompositeOperation = "source-over";
    lightCtx.filter = "none";
    // Wipe the mask first: fills only cover the dark rooms' rects, so any
    // content left from last frame (camera moved / level changed) would
    // otherwise be composited again and darken other levels.
    lightCtx.clearRect(0, 0, lightCanvas.width, lightCanvas.height);
    lightCtx.fillStyle = "rgb(3,4,10)";
    // Fill only the dark rooms' rects — lit rooms are never darkened.
    for (const i of darks) {
      const m = world.maps[i];
      lightCtx.fillRect((m.x - snapX) * scale, (m.y - snapY) * scale,
                        m.w * scale, m.h * scale);
    }

    lightCtx.globalCompositeOperation = "destination-out";

    // Torch flood: the flickered ray polygon, blurred so the edge isn't
    // razor sharp. Filled with a radial gradient so light dims the farther
    // it travels, punched at flameIntensity alpha so the whole flood pulses
    // like fire. The polygon crosses doorways, so it cuts through every
    // overlay it overlaps — and never past a wall (scale ≤ 1).
    if (torchLit && lightRadius > 0) {
      const ox = player.x + PLAYER_W / 2;
      const oy = player.y + PLAYER_H / 2;
      const falloff = lightCtx.createRadialGradient(px, py, 0, px, py, lightRadius * scale);
      falloff.addColorStop(0, "rgba(255,255,255,1)");
      falloff.addColorStop(1, "rgba(255,255,255,0)");
      lightCtx.filter = "blur(3px)";
      lightCtx.fillStyle = falloff;
      lightCtx.globalAlpha = flameIntensity(anim.time);
      traceLightPolygon(lightCtx, ox, oy, snapX, snapY, scale, anim.time);
      lightCtx.fill();
      lightCtx.globalAlpha = 1;
      lightCtx.filter = "none";
    }

    // Ambient vision: only inside the player's own dark room, and only
    // while the torch is out (clipped to the room so it can't bleed
    // through walls into a neighbour).
    if (!torchLit) {
      const pi = levelIndexAt(player.x + PLAYER_W / 2, player.y + PLAYER_H / 2);
      if (pi !== -1 && darks.includes(pi)) {
        const m = world.maps[pi];
        lightCtx.save();
        lightCtx.beginPath();
        lightCtx.rect((m.x - snapX) * scale, (m.y - snapY) * scale,
                      m.w * scale, m.h * scale);
        lightCtx.clip();
        const glow = lightCtx.createRadialGradient(px, py, 0, px, py, PLAYER_GLOW_R * scale);
        glow.addColorStop(0, "rgba(255,255,255,1)");
        glow.addColorStop(0.55, "rgba(255,255,255,0.6)");
        glow.addColorStop(1, "rgba(255,255,255,0)");
        lightCtx.fillStyle = glow;
        lightCtx.beginPath();
        lightCtx.arc(px, py, PLAYER_GLOW_R * scale, 0, Math.PI * 2);
        lightCtx.fill();
        lightCtx.restore();
      }
    }

    // Prize shimmer: passive items pulse a soft light hole through the dark
    // so the goal glimmers before you reach it.
    for (const item of world.items) {
      if (!item.passive) continue;
      const ix = (item.x * CELL + CELL / 2 - snapX) * scale;
      const iy = (item.y * CELL + CELL / 2 - snapY) * scale;
      const r = (24 + 4 * Math.sin(anim.time * 3 + item.x)) * scale;
      const shimmer = lightCtx.createRadialGradient(ix, iy, 0, ix, iy, r);
      shimmer.addColorStop(0, "rgba(255,255,255,0.95)");
      shimmer.addColorStop(0.5, "rgba(255,255,255,0.35)");
      shimmer.addColorStop(1, "rgba(255,255,255,0)");
      lightCtx.fillStyle = shimmer;
      lightCtx.beginPath();
      lightCtx.arc(ix, iy, r, 0, Math.PI * 2);
      lightCtx.fill();
    }

    lightCtx.globalCompositeOperation = "source-over";
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    ctx.drawImage(lightCanvas, 0, 0);

    // Fire tint: the same flickered polygon filled with a white-hot →
    // orange → ember-red ramp under "soft-light", so the revealed walls and
    // floor read as flame-lit instead of neutral brightness.
    if (torchLit && lightRadius > 0) {
      const ox = player.x + PLAYER_W / 2;
      const oy = player.y + PLAYER_H / 2;
      const flick = flameIntensity(anim.time);
      const tint = ctx.createRadialGradient(px, py, 0, px, py, lightRadius * scale);
      tint.addColorStop(0, `rgba(255,210,140,${0.55 * flick})`);
      tint.addColorStop(0.45, `rgba(255,130,40,${0.5 * flick})`);
      tint.addColorStop(1, "rgba(160,35,10,0)");
      ctx.globalCompositeOperation = "soft-light";
      ctx.fillStyle = tint;
      traceLightPolygon(ctx, ox, oy, snapX, snapY, scale, anim.time);
      ctx.fill();
      ctx.globalCompositeOperation = "source-over";
    }
  }

  // Warm glow + embers + swaying flame core, additive, whenever the torch
  // is lit — always drawn in screen space (identity transform), even when
  // no dark room is in view.
  if (torchLit) {
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    const flick = flameIntensity(anim.time);
    ctx.globalCompositeOperation = "lighter";
    if (lightRadius > 0) {
      const flood = ctx.createRadialGradient(px, py, 0, px, py, lightRadius * scale);
      flood.addColorStop(0, `rgba(255,190,110,${0.30 * flick})`);
      flood.addColorStop(0.35, `rgba(255,150,60,${0.14 * flick})`);
      flood.addColorStop(1, "rgba(255,120,40,0)");
      ctx.fillStyle = flood;
      ctx.beginPath();
      ctx.arc(px, py, lightRadius * scale, 0, Math.PI * 2);
      ctx.fill();
    }

    // Embers: tiny sparks rising off the flame with a lateral sway,
    // shrinking and fading over their life (drawn under "lighter").
    for (const e of embers) {
      const u = e.life / EMBER_LIFE;
      const a = (1 - u) * 0.8;
      const r = Math.max((1.6 - u) * scale, 0.5);
      const ex = (e.x - snapX) * scale;
      const ey = (e.y - snapY) * scale;
      const spark = ctx.createRadialGradient(ex, ey, 0, ex, ey, r);
      spark.addColorStop(0, `rgba(255,200,120,${a})`);
      spark.addColorStop(1, "rgba(255,90,20,0)");
      ctx.fillStyle = spark;
      ctx.beginPath();
      ctx.arc(ex, ey, r, 0, Math.PI * 2);
      ctx.fill();
    }

    // Flame core: a tall teardrop that sways side to side and pulses with
    // the same flicker as the flood.
    const coreR = 5 * scale * (0.9 + 0.1 * flick);
    const sway = Math.sin(anim.time * 7) * coreR * 0.15;
    const cx = px + sway;
    const cy = py - coreR * 0.35;
    const core = ctx.createRadialGradient(cx, cy, 0, cx, cy, coreR * 1.3);
    core.addColorStop(0, "rgba(255,250,220,0.95)");
    core.addColorStop(0.4, "rgba(255,180,70,0.6)");
    core.addColorStop(1, "rgba(255,110,30,0)");
    ctx.fillStyle = core;
    ctx.beginPath();
    ctx.ellipse(cx, cy, coreR * 0.7, coreR * 1.1, 0, 0, Math.PI * 2);
    ctx.fill();
    ctx.globalCompositeOperation = "source-over";
  }
}

function drawDamageFlash() {
  if (health.flash <= 0) return;
  const strength = health.flash / DAMAGE_FLASH;
  ctx.save();
  ctx.setTransform(1, 0, 0, 1, 0, 0);
  const cx = canvas.width / 2;
  const cy = canvas.height / 2;
  const outer = Math.hypot(cx, cy);
  const glow = ctx.createRadialGradient(cx, cy, outer * 0.35, cx, cy, outer);
  glow.addColorStop(0, "rgba(230, 20, 20, 0)");
  glow.addColorStop(1, `rgba(230, 20, 20, ${0.55 * strength})`);
  ctx.fillStyle = glow;
  ctx.fillRect(0, 0, canvas.width, canvas.height);
  ctx.restore();
}

// Passive turquoise aura: an additive halo drawn above the darkness (screen
// space) so it stays visible anywhere, pulsing gently with time.
function drawPassiveGlow(snapX, snapY, scale) {
  if (!playerPassives.has("turquoise-glow")) return;
  ctx.setTransform(1, 0, 0, 1, 0, 0);
  ctx.globalCompositeOperation = "lighter";
  const px = (player.x + PLAYER_W / 2 - snapX) * scale;
  const py = (player.y + PLAYER_H / 2 - snapY) * scale;
  const pulse = 0.75 + 0.25 * Math.sin(anim.time * 2.5);
  const r = 24 * scale * pulse;
  const halo = ctx.createRadialGradient(px, py, 0, px, py, r);
  halo.addColorStop(0, "rgba(64,224,208,0.40)");
  halo.addColorStop(0.45, "rgba(64,224,208,0.18)");
  halo.addColorStop(1, "rgba(64,224,208,0)");
  ctx.fillStyle = halo;
  ctx.beginPath();
  ctx.arc(px, py, r, 0, Math.PI * 2);
  ctx.fill();
  // Brighter core hugging the feet.
  const coreR = 9 * scale;
  const core = ctx.createRadialGradient(px, py, 0, px, py, coreR);
  core.addColorStop(0, "rgba(180,255,240,0.55)");
  core.addColorStop(1, "rgba(64,224,208,0)");
  ctx.fillStyle = core;
  ctx.beginPath();
  ctx.arc(px, py, coreR, 0, Math.PI * 2);
  ctx.fill();
  ctx.globalCompositeOperation = "source-over";
}

// One-shot claim bloom: a turquoise flash + ring expanding from the player
// the moment the objective is absorbed, fading out over REVEAL_TIME.
function drawClaimGlow(snapX, snapY, scale) {
  const p = Math.min(1, revealT / REVEAL_TIME);
  const cx = (player.x + PLAYER_W / 2 - snapX) * scale;
  const cy = (player.y + PLAYER_H / 2 - snapY) * scale;
  const diag = Math.hypot(canvas.width, canvas.height);
  const a = p < 0.12 ? p / 0.12 : Math.max(0, 1 - (p - 0.12) / 0.88);
  ctx.setTransform(1, 0, 0, 1, 0, 0);
  ctx.globalCompositeOperation = "lighter";
  const bloom = ctx.createRadialGradient(cx, cy, 0, cx, cy, (0.15 + 1.35 * p) * diag);
  bloom.addColorStop(0, `rgba(200,255,246,${0.9 * a})`);
  bloom.addColorStop(0.3, `rgba(64,224,208,${0.5 * a})`);
  bloom.addColorStop(1, "rgba(64,224,208,0)");
  ctx.fillStyle = bloom;
  ctx.fillRect(0, 0, canvas.width, canvas.height);
  ctx.strokeStyle = `rgba(190,255,244,${0.85 * a})`;
  ctx.lineWidth = Math.max(1, 5 * (1 - p));
  ctx.beginPath();
  ctx.arc(cx, cy, p * diag, 0, Math.PI * 2);
  ctx.stroke();
  ctx.globalCompositeOperation = "source-over";
}

// ----------------------------------------------------------------- HUD

// Built-in 5x7 pixel font: every glyph is 7 rows of 5 cells. Kept in code so
// the HUD has no external font dependency and stays crisp at any scale.
const HUD_FONT = {
  "A": [".###.", "#...#", "#...#", "#####", "#...#", "#...#", "#...#"],
  "B": ["####.", "#...#", "#...#", "####.", "#...#", "#...#", "####."],
  "C": [".###.", "#...#", "#....", "#....", "#....", "#...#", ".###."],
  "D": ["####.", "#...#", "#...#", "#...#", "#...#", "#...#", "####."],
  "E": ["#####", "#....", "#....", "####.", "#....", "#....", "#####"],
  "F": ["#####", "#....", "#....", "####.", "#....", "#....", "#...."],
  "G": [".###.", "#...#", "#....", "#.###", "#...#", "#...#", ".###."],
  "H": ["#...#", "#...#", "#...#", "#####", "#...#", "#...#", "#...#"],
  "I": [" ### ", "  #  ", "  #  ", "  #  ", "  #  ", "  #  ", " ### "],
  "J": ["..###", "...#.", "...#.", "...#.", "...#.", "#..#.", ".##.."],
  "K": ["#...#", "#..#.", "#.#..", "##...", "#.#..", "#..#.", "#...#"],
  "L": ["#....", "#....", "#....", "#....", "#....", "#....", "#####"],
  "M": ["#...#", "##.##", "#.#.#", "#.#.#", "#...#", "#...#", "#...#"],
  "N": ["#...#", "##..#", "#.#.#", "#.#.#", "#..##", "#...#", "#...#"],
  "O": [".###.", "#...#", "#...#", "#...#", "#...#", "#...#", ".###."],
  "P": ["####.", "#...#", "#...#", "####.", "#....", "#....", "#...."],
  "Q": [".###.", "#...#", "#...#", "#...#", "#.#.#", "#..#.", ".##.#"],
  "R": ["####.", "#...#", "#...#", "####.", "#.#..", "#..#.", "#...#"],
  "S": [".####", "#....", "#....", ".###.", "....#", "....#", "####."],
  "T": ["#####", "..#..", "..#..", "..#..", "..#..", "..#..", "..#.."],
  "U": ["#...#", "#...#", "#...#", "#...#", "#...#", "#...#", ".###."],
  "V": ["#...#", "#...#", "#...#", "#...#", "#...#", ".#.#.", "..#.."],
  "W": ["#...#", "#...#", "#...#", "#.#.#", "#.#.#", "#.#.#", ".#.#."],
  "X": ["#...#", "#...#", ".#.#.", "..#..", ".#.#.", "#...#", "#...#"],
  "Y": ["#...#", "#...#", ".#.#.", "..#..", "..#..", "..#..", "..#.."],
  "Z": ["#####", "....#", "...#.", "..#..", ".#...", "#....", "#####"],
  "0": [".###.", "#...#", "#..##", "#.#.#", "##..#", "#...#", ".###."],
  "1": ["..#..", ".##..", "..#..", "..#..", "..#..", "..#..", ".###."],
  "2": [".###.", "#...#", "....#", "...#.", "..#..", ".#...", "#####"],
  "3": ["####.", "....#", "....#", ".###.", "....#", "....#", "####."],
  "4": ["...#.", "..##.", ".#.#.", "#..#.", "#####", "...#.", "...#."],
  "5": ["#####", "#....", "####.", "....#", "....#", "#...#", ".###."],
  "6": [".###.", "#....", "#....", "####.", "#...#", "#...#", ".###."],
  "7": ["#####", "....#", "...#.", "..#..", ".#...", ".#...", ".#..."],
  "8": [".###.", "#...#", "#...#", ".###.", "#...#", "#...#", ".###."],
  "9": [".###.", "#...#", "#...#", ".####", "....#", "....#", ".###."],
  " ": [".....", ".....", ".....", ".....", ".....", ".....", "....."],
  ".": [".....", ".....", ".....", ".....", ".....", "..#..", "..#.."],
  ",": [".....", ".....", ".....", ".....", ".....", "..#..", ".#..."],
  ":": [".....", ".....", "..#..", "..#..", ".....", "..#..", "..#.."],
  ";": [".....", ".....", "..#..", "..#..", ".....", "..#..", ".#..."],
  "-": [".....", ".....", ".....", ".###.", ".....", ".....", "....."],
  "+": [".....", ".....", "..#..", ".###.", "..#..", ".....", "....."],
  "/": ["....#", "....#", "...#.", "..#..", ".#...", "#....", "#...."],
  "=": [".....", ".....", ".###.", ".....", ".###.", ".....", "....."],
  "'": ["..#..", "..#..", ".....", ".....", ".....", ".....", "....."],
  "!": ["..#..", "..#..", "..#..", "..#..", "..#..", ".....", "..#.."],
  "?": [".###.", "#...#", "....#", "...#.", "..#..", ".....", "..#.."],
  "(": ["...#.", "..#..", ".#...", ".#...", ".#...", "..#..", "...#."],
  ")": [".#...", "..#..", "...#.", "...#.", "...#.", "..#..", ".#..."],
  "·": [".....", ".....", ".....", "..#..", "..#..", ".....", "....."],
  "…": [".....", ".....", ".....", ".....", ".....", ".....", "#.#.#"],
  "_": [".....", ".....", ".....", ".....", ".....", ".....", "#####"],
  "#": [".....", ".#.#.", "#####", ".#.#.", "#####", ".#.#.", "....."],
  "&": [".##..", "#..#.", "#.#..", ".#...", "#.#.#", "#..#.", ".##.#"],
  "*": [".....", "..#..", "#.#.#", ".###.", "#.#.#", "..#..", "....."],
  "%": ["##..#", "##.#.", "...#.", "..#..", ".#...", "#.##.", "#..##"],
  "\"": [".#.#.", ".#.#.", ".....", ".....", ".....", ".....", "....."],
  "|": ["..#..", "..#..", "..#..", "..#..", "..#..", "..#..", "..#.."],
};
const HUD_COLORS = {
  text: "#f4ead2",
  muted: "#9fb2d6",
  gold: "#ffcf6e",
  turquoise: "#40e0d0",
  shadow: "#05070d",
  flash: "#ffe08a",
};

function normalizeHudText(text) {
  return String(text ?? "")
    .toUpperCase()
    .replace(/[\u2018\u2019]/g, "'")
    .replace(/[\u201c\u201d]/g, "\"")
    .replace(/[\u2013\u2014]/g, "-")
    .replace(/\u00d7/g, "X")
    .replace(/[\u2022\u00b7\u2219]/g, "·")
    .replace(/\u2026/g, "…")
    .replace(/\s+/g, " ");
}

function hudTextWidth(text) {
  const count = Array.from(normalizeHudText(text)).length;
  return count ? count * 6 - 1 : 0;
}

function fitHudText(text, maxWidth = Infinity) {
  const value = normalizeHudText(text);
  const chars = Array.from(value);
  if (!chars.length || maxWidth === Infinity) return value;
  if (chars.length * 6 - 1 <= maxWidth) return value;
  const maxChars = Math.floor((maxWidth + 1) / 6);
  if (maxChars <= 0) return "";
  if (maxChars <= 2) return chars.slice(0, maxChars).join("");
  return chars.slice(0, maxChars - 1).join("") + "…";
}

function drawHudTextRaw(text, x, y, color) {
  const c = hudCtx;
  c.fillStyle = color;
  let cursor = x;
  for (const ch of text) {
    const glyph = HUD_FONT[ch] || HUD_FONT["?"];
    for (let row = 0; row < 7; row++) {
      const line = glyph[row];
      let col = 0;
      while (col < 5) {
        if (line[col] !== "#") { col++; continue; }
        let end = col + 1;
        while (end < 5 && line[end] === "#") end++;
        c.fillRect(cursor + col, y + row, end - col, 1);
        col = end;
      }
    }
    cursor += 6;
  }
}

function drawHudText(text, x, y, color, maxWidth = Infinity, align = "left") {
  const fitted = fitHudText(text, maxWidth);
  if (!fitted) return 0;
  const width = hudTextWidth(fitted);
  const startX = align === "right" ? x - width : x;
  drawHudTextRaw(fitted, startX + 1, y + 1, HUD_COLORS.shadow);
  drawHudTextRaw(fitted, startX, y, color);
  return width;
}

function drawHudAtlasTile(id, dx, dy) {
  const tile = tiles.get(id);
  if (!tile) return;
  const [sx, sy, sw, sh] = tile.rect;
  hudCtx.drawImage(sheet, sx, sy, sw, sh, dx, dy, sw, sh);
}

function drawHudSprite(tile, dx, dy) {
  if (!tile) return;
  const [sx, sy, sw, sh] = tile.rect;
  hudCtx.drawImage(sheet, sx, sy, sw, sh, dx, dy, sw, sh);
}

// 9-slice the 16px HUD panel tile so borders keep their exact pixels at any
// width while the interior stretches.
function drawHudPanel(x, y, w, h) {
  if (w < 4 || h < 4) return;
  const tile = tiles.get(HUD_TILE.panel);
  if (!tile) {
    hudCtx.fillStyle = "#121a2b";
    hudCtx.fillRect(x, y, w, h);
    return;
  }
  const c = hudCtx;
  const [ax, ay] = tile.rect;
  const s = 16;
  const b = 2;
  const sm = s - b * 2;
  const mw = w - b * 2;
  const mh = h - b * 2;
  c.drawImage(sheet, ax, ay, b, b, x, y, b, b);
  c.drawImage(sheet, ax + s - b, ay, b, b, x + w - b, y, b, b);
  c.drawImage(sheet, ax, ay + s - b, b, b, x, y + h - b, b, b);
  c.drawImage(sheet, ax + s - b, ay + s - b, b, b, x + w - b, y + h - b, b, b);
  c.drawImage(sheet, ax + b, ay, sm, b, x + b, y, mw, b);
  c.drawImage(sheet, ax + b, ay + s - b, sm, b, x + b, y + h - b, mw, b);
  c.drawImage(sheet, ax, ay + b, b, sm, x, y + b, b, mh);
  c.drawImage(sheet, ax + s - b, ay + b, b, sm, x + w - b, y + b, b, mh);
  c.drawImage(sheet, ax + b, ay + b, sm, sm, x + b, y + b, mw, mh);
}

function resizeHud() {
  if (!hudCanvas || !hudCtx) return;
  const dpr = viewport.dpr;
  hudCanvas.width = Math.max(1, Math.floor(viewport.w * dpr));
  hudCanvas.height = Math.max(1, Math.round(HUD_HEIGHT * hudScale));
  hudCanvas.style.width = viewport.w + "px";
  hudCanvas.style.height = hudCssH + "px";
  hudViewW = Math.floor(hudCanvas.width / hudScale);
  hudCtx.imageSmoothingEnabled = false;
}

function drawHud() {
  if (!hudCtx || !hudViewW || !sheet.complete) return;
  const c = hudCtx;
  c.setTransform(1, 0, 0, 1, 0, 0);
  c.clearRect(0, 0, hudCanvas.width, hudCanvas.height);
  c.imageSmoothingEnabled = false;
  c.setTransform(hudScale, 0, 0, hudScale, 0, 0);

  const W = hudViewW;
  const margin = W >= 420 ? 4 : W >= 210 ? 3 : 2;
  const gap = margin;
  const panelY = 4;
  const panelH = 22;
  const heartsW = W < 200 ? 48 : 52;
  const heartsX = margin;

  // Hearts panel.
  drawHudPanel(heartsX, panelY, heartsW, panelH);
  const heartSpan = 16 + 14 * (MAX_HEALTH - 1);
  const heartX = heartsX + Math.floor((heartsW - heartSpan) / 2);
  const shake = health.flash > 0
    ? (Math.floor(anim.time * 60) % 2 === 0 ? -1 : 1)
    : 0;
  const lowHealthBob = health.current === 1 && Math.floor(anim.time * 5) % 2 === 0
    ? 1 : 0;
  for (let i = 0; i < MAX_HEALTH; i++) {
    const remaining = health.current - i;
    const id = remaining >= 1 ? HUD_TILE.heartFull
      : remaining >= 0.5 ? HUD_TILE.heartHalf
      : HUD_TILE.heartEmpty;
    drawHudAtlasTile(id, heartX + i * 14 + shake, panelY + 3 - lowHealthBob);
  }

  const available = W - margin * 2 - heartsW - gap * 2;
  if (available < 55) return; // extremely narrow: keep the hearts readable

  // Item panel: fixed 16px slot + text columns. At narrow widths the text
  // budget shrinks so the right-hand info panel keeps enough room for its title.
  const fullBudget = 65;
  const infoMinW = Math.min(76, Math.ceil(available * 0.52));
  let itemBudget = Math.min(fullBudget, available - infoMinW - 26);
  itemBudget = Math.max(29, itemBudget);
  const itemW = itemBudget + 26;
  const infoW = Math.max(0, available - itemW);

  const itemX = heartsX + heartsW + gap;
  const slotX = itemX + 3;
  const slotY = panelY + 3;
  drawHudPanel(itemX, panelY, itemW, panelH);
  drawHudAtlasTile(HUD_TILE.slot, slotX, slotY);

  let line1;
  let line2;
  let line1Color = HUD_COLORS.muted;
  let line2Color = HUD_COLORS.text;
  const heldTile = heldItem ? tiles.get(heldItem.tile) : null;
  const rawName = heldItem ? (heldTile?.name || "Item").toUpperCase() : "";

  if (heldItem) {
    if (itemBudget >= 47) {
      line1 = "HOLDING";
      const pretty = `${rawName} · WT ${heldItem.weight}`;
      const compact = `${rawName} WT${heldItem.weight}`;
      if (hudTextWidth(pretty) <= itemBudget) {
        line2 = pretty;
      } else if (hudTextWidth(compact) <= itemBudget) {
        line2 = compact;
      } else {
        // Keep the weight visible while shortening a long item name.
        const suffix = `WT${heldItem.weight}`;
        const totalChars = Math.floor((itemBudget + 1) / 6);
        const nameChars = totalChars - suffix.length - 1;
        const chars = Array.from(rawName);
        let shortName;
        if (chars.length <= nameChars) shortName = rawName;
        else if (nameChars >= 3) shortName = chars.slice(0, nameChars - 1).join("") + "…";
        else shortName = chars.slice(0, Math.max(0, nameChars)).join("");
        line2 = shortName ? `${shortName} ${suffix}` : suffix;
      }
      line1Color = HUD_COLORS.muted;
      line2Color = HUD_COLORS.text;
    } else {
      line1 = rawName;
      line2 = `WT ${heldItem.weight}`;
      line1Color = HUD_COLORS.text;
      line2Color = HUD_COLORS.muted;
    }
    if (hudItemFlash > 0) line1Color = HUD_COLORS.gold;
    if (heldTile) drawHudSprite(heldTile, slotX, slotY);
    else drawHudAtlasTile(HUD_TILE.emptyHand, slotX, slotY);
  } else if (playerPassives.has("turquoise-glow")) {
    // Hands are empty but a passive is active: show it in the slot.
    line1 = "PASSIVE";
    line2 = "GLOW";
    line1Color = HUD_COLORS.muted;
    line2Color = HUD_COLORS.turquoise;
    if (hudItemFlash > 0) line2Color = HUD_COLORS.flash;
    const orb = tiles.get(ORB_ANIM_FRAMES[Math.floor(anim.time * 6) % ORB_ANIM_FRAMES.length]);
    if (orb) drawHudSprite(orb, slotX, slotY);
    else drawHudAtlasTile(HUD_TILE.emptyHand, slotX, slotY);
  } else {
    line1 = "HANDS";
    line2 = "EMPTY";
    if (hudItemFlash > 0) line1Color = HUD_COLORS.gold;
    drawHudAtlasTile(HUD_TILE.emptyHand, slotX, slotY);
  }

  if (hudItemFlash > 0) {
    c.globalAlpha = Math.min(1, hudItemFlash);
    c.fillStyle = HUD_COLORS.flash;
    c.fillRect(slotX + 1, slotY + 1, 14, 1);
    c.fillRect(slotX + 1, slotY + 14, 14, 1);
    c.fillRect(slotX + 1, slotY + 2, 1, 12);
    c.fillRect(slotX + 14, slotY + 2, 1, 12);
    c.globalAlpha = 1;
  }

  const itemTextX = itemX + 23;
  drawHudText(line1, itemTextX, panelY + 3, line1Color, itemBudget, "left");
  drawHudText(line2, itemTextX, panelY + 12, line2Color, itemBudget, "left");

  // Right info panel: level title + the longest controls hint that fits.
  if (infoW >= 12) {
    const infoX = itemX + itemW + gap;
    drawHudPanel(infoX, panelY, infoW, panelH);
    const maxTextW = infoW - 6;
    if (maxTextW >= 5) {
      const textRight = infoX + infoW - 3;
      drawHudText(hudTitle, textRight, panelY + 3, HUD_COLORS.text, maxTextW, "right");
      let hint = "";
      const hints = playerChessboard() ? HUD_KNIGHT_HINTS : HUD_HINTS;
      for (const candidate of hints) {
        if (hudTextWidth(candidate) <= maxTextW) { hint = candidate; break; }
      }
      if (hint) {
        drawHudText(hint, textRight, panelY + 12, HUD_COLORS.muted, maxTextW, "right");
      }
    }
  }
}

function render() {
  const { w, h, dpr } = viewport;
  ctx.imageSmoothingEnabled = false;
  ctx.setTransform(1, 0, 0, 1, 0, 0);
  ctx.fillStyle = "#05060a";
  ctx.fillRect(0, 0, canvas.width, canvas.height);

  const scale = camera.zoom * dpr;
  // Snap the view origin to whole device pixels: adjacent tiles always share
  // an integer edge, so no seams shimmer while the camera glides.
  const snapX = Math.round(camera.x * scale) / scale;
  const snapY = Math.round(camera.y * scale) / scale;
  ctx.setTransform(scale, 0, 0, scale, -snapX * scale, -snapY * scale);

  // Visible cell range (1 cell of margin).
  const x0 = Math.max(0, Math.floor(camera.x / CELL) - 1);
  const y0 = Math.max(0, Math.floor(camera.y / CELL) - 1);
  const x1 = Math.min(world.width - 1, Math.ceil((camera.x + w / camera.zoom) / CELL) + 1);
  const y1 = Math.min(world.height - 1, Math.ceil((camera.y + h / camera.zoom) / CELL) + 1);

  // Layers below "Foreground" render first…
  const foregroundIndex = Math.max(0, world.layerOrder.indexOf("Foreground"));
  for (let li = 0; li < foregroundIndex && li < world.layerOrder.length; li++) {
    drawLayerRange(world.layers.get(world.layerOrder[li]), x0, y0, x1, y1);
  }

  // Pressure plate markers and loose items belong to the floor: draw them
  // before the player so the character walks over them instead of being covered.
  drawPlates(x0, y0, x1, y1);
  drawItems(x0, y0, x1, y1);
  drawKnightMoves(x0, y0, x1, y1);
  drawChessTrail(x0, y0, x1, y1);
  drawChessSign(x0, y0, x1, y1);
  drawChessDoor(x0, y0, x1, y1);

  // …then the player (LPC sprite anchored by its shadow to the feet box)…
  const sprite = currentSprite();
  const blinking = health.invuln > 0 && health.flash <= 0
    && Math.floor(anim.time * 18) % 2 === 0;
  if (sprite && !blinking) {
    const size = 64 * SPRITE_SCALE;
    const snap = (v) => Math.round(v * scale) / scale;
    const drawX = snap(player.x + PLAYER_W / 2 - SHADOW_X * SPRITE_SCALE);
    const drawY = snap(player.y + PLAYER_H - SHADOW_Y * SPRITE_SCALE);
    ctx.drawImage(sprite, drawX, drawY, size, size);
  }

  // …then "Foreground" and any layers above it cover him.
  for (let li = foregroundIndex; li < world.layerOrder.length; li++) {
    drawLayerRange(world.layers.get(world.layerOrder[li]), x0, y0, x1, y1);
  }

  // A carried item rides above the player's head, over the map.
  drawHeldItem();

  // Darkness/lighting, then the claim bloom, red damage flash, HUD.
  renderDarkness(snapX, snapY, scale);
  drawPassiveGlow(snapX, snapY, scale);
  if (revealT >= 0) drawClaimGlow(snapX, snapY, scale);
  drawDamageFlash();
  drawHud();
}

// Capped lead applied to the aim point in the direction of travel.
function lookAheadOffset(velocity) {
  return Math.max(-LOOK_AHEAD_MAX, Math.min(LOOK_AHEAD_MAX, velocity * LOOK_AHEAD));
}

// Desired camera position for a dead zone: hold while the aim sits inside
// the center rectangle, otherwise chase only far enough to reach its edge.
function deadZoneTarget(camPos, aim, viewSize, zoneFraction) {
  const half = viewSize * zoneFraction / 2;
  const offset = aim - camPos;
  if (offset < viewSize / 2 - half) return aim - (viewSize / 2 - half);
  if (offset > viewSize / 2 + half) return aim - (viewSize / 2 + half);
  return camPos;
}

// Zoom at which the whole level fits the viewport (with a small margin).
function fitZoomFor(map) {
  const fit = Math.min(viewport.w / map.w, viewport.h / map.h) * FIT_PADDING;
  return Math.max(MIN_FIT_ZOOM, Math.min(MAX_FIT_ZOOM, fit));
}

// Index of the level whose rect contains the point (topmost/last wins),
// or -1 when outside every level.
function levelIndexAt(px, py) {
  let found = -1;
  for (let i = 0; i < world.maps.length; i++) {
    const map = world.maps[i];
    if (px >= map.x && px < map.x + map.w && py >= map.y && py < map.y + map.h) {
      found = i;
    }
  }
  return found;
}

// Lock the view to a level rect: center it when it fits the screen,
// otherwise clamp inside its bounds.
function clampToLevel(map, viewW, viewH) {
  camera.x = map.w <= viewW
    ? map.x + (map.w - viewW) / 2
    : Math.max(map.x, Math.min(map.x + map.w - viewW, camera.x));
  camera.y = map.h <= viewH
    ? map.y + (map.h - viewH) / 2
    : Math.max(map.y, Math.min(map.y + map.h - viewH, camera.y));
}

function updateHudLevel() {
  const map = world.maps[activeLevel];
  hudTitle = map ? (map.title || "untitled") : "loading…";
  document.getElementById("world-title").textContent = map
    ? `${activeLevel + 1}/${world.maps.length} · ${map.title || "untitled"}`
    : "loading…";
}

function updateCamera(dt = 1 / 60) {
  // Level tracking: entering a new level fits the view to it.
  const index = levelIndexAt(player.x + PLAYER_W / 2, player.y + PLAYER_H / 2);
  if (index !== -1 && index !== activeLevel) {
    activeLevel = index;
    camera.zoomTarget = fitZoomFor(world.maps[index]);
    recenter = true;
    updateHudLevel();
  }

  // Ease zoom toward the fit (or a manual +/- level).
  const zt = 1 - Math.exp(-ZOOM_SMOOTH * dt);
  camera.zoom += (camera.zoomTarget - camera.zoom) * zt;
  if (Math.abs(camera.zoomTarget - camera.zoom) < 1e-3) camera.zoom = camera.zoomTarget;

  const viewW = viewport.w / camera.zoom;
  const viewH = viewport.h / camera.zoom;
  const map = world.maps[activeLevel] || { x: 0, y: 0, w: world.pixelWidth, h: world.pixelHeight };

  if (recenter) {
    // Glide to a centered view of the new level — the dead zone is bypassed
    // so room transitions always complete, then normal tracking resumes.
    const targetX = map.x + map.w / 2 - viewW / 2;
    const targetY = map.y + map.h / 2 - viewH / 2;
    const t = 1 - Math.exp(-CAMERA_SMOOTH * dt);
    camera.x += (targetX - camera.x) * t;
    camera.y += (targetY - camera.y) * t;
    if (Math.abs(targetX - camera.x) < 0.5 && Math.abs(targetY - camera.y) < 0.5
        && camera.zoom === camera.zoomTarget) {
      camera.x = targetX;
      camera.y = targetY;
      recenter = false;
    }
  } else {
    // Dead zone: hold while the aim point sits inside the center rectangle —
    // small shuffles never move the camera. Otherwise chase to its edge.
    const aimX = player.x + PLAYER_W / 2 + lookAheadOffset(player.vx);
    const aimY = player.y + PLAYER_H / 2 + lookAheadOffset(player.vy);
    const targetX = deadZoneTarget(camera.x, aimX, viewW, DEAD_ZONE_X);
    const targetY = deadZoneTarget(camera.y, aimY, viewH, DEAD_ZONE_Y);
    // Exponential smoothing: frame-rate independent, eases out as it
    // converges, and feels the same at 30/60/144 Hz.
    const t = 1 - Math.exp(-CAMERA_SMOOTH * dt);
    camera.x += (targetX - camera.x) * t;
    camera.y += (targetY - camera.y) * t;
  }

  // No clamping while gliding — for fitted levels the clamp would force the
  // center instantly and kill the transition. The glide lands exactly on the
  // clamp target, so hand-off is seamless.
  if (!recenter) clampToLevel(map, viewW, viewH);
}

function resize() {
  viewport.dpr = Math.min(window.devicePixelRatio || 1, 2);
  viewport.w = window.innerWidth;

  // The HUD lives in its own strip at the top of the window: reserve its
  // height up front (HUD art at an integer scale) so the game view below it
  // is never covered. The strip height is published as --hud-h for CSS.
  if (hudCanvas && hudCtx) {
    const cssUnit = viewport.w >= 1700 ? 4 : viewport.w >= 900 ? 3 : 2;
    hudScale = Math.max(1, Math.floor(cssUnit * viewport.dpr));
    hudCssH = HUD_HEIGHT * hudScale / viewport.dpr;
  } else {
    hudCssH = 0;
  }
  document.documentElement.style.setProperty("--hud-h", hudCssH + "px");

  viewport.h = Math.max(1, window.innerHeight - hudCssH);
  canvas.width = Math.floor(viewport.w * viewport.dpr);
  canvas.height = Math.floor(viewport.h * viewport.dpr);
  canvas.style.width = viewport.w + "px";
  canvas.style.height = viewport.h + "px";
  ctx.imageSmoothingEnabled = false;
  resizeHud();
  // Keep the active level fitted after a window resize.
  if (activeLevel !== -1) camera.zoomTarget = fitZoomFor(world.maps[activeLevel]);
}

// ---------------------------------------------------------------- main loop

let lastTime = 0;

function frame(time) {
  const dt = Math.min((time - lastTime) / 1000, 0.05);
  lastTime = time;

  const onChessboard = playerChessboard() !== null;
  let dx = 0;
  let dy = 0;
  if (onChessboard) {
    // Movement on a chessboard is turn-based: each keypress is one knight
    // jump. Held movement keys must not slide the player across squares.
    keys.clear();
  } else {
    if (keys.has("arrowleft") || keys.has("a")) dx -= 1;
    if (keys.has("arrowright") || keys.has("d")) dx += 1;
    if (keys.has("arrowup") || keys.has("w")) dy -= 1;
    if (keys.has("arrowdown") || keys.has("s")) dy += 1;
    if (dx && dy) {
      const inv = Math.SQRT1_2;
      dx *= inv;
      dy *= inv;
    }
  }
  const oldX = player.x;
  const oldY = player.y;
  const carryScale = heldItem ? 1 / (1 + heldItem.weight * CARRY_SPEED_PENALTY) : 1;
  movePlayer(dx * PLAYER_SPEED * carryScale * dt, dy * PLAYER_SPEED * carryScale * dt);
  updatePlates();
  updateHazards(dt);
  updatePassivePickup();
  updateChess();
  if (dt > 0) {
    player.vx = (player.x - oldX) / dt;
    player.vy = (player.y - oldY) / dt;
  }

  // Facing + walk/idle animation state (LPC has no diagonal frames, so the
  // dominant axis decides which way to face).
  anim.moving = dx !== 0 || dy !== 0;
  if (anim.moving) {
    if (dx !== 0 && Math.abs(dx) >= Math.abs(dy)) {
      anim.facing = dx < 0 ? "left" : "right";
    } else {
      anim.facing = dy < 0 ? "up" : "down";
    }
  }
  anim.time += dt;
  if (hudItemFlash > 0) hudItemFlash = Math.max(0, hudItemFlash - dt * 4);
  if (revealT >= 0) {
    revealT += dt;
    if (revealT >= REVEAL_TIME) revealT = -1;
  }

  updateTorchLight(dt);
  updateEmbers(dt);
  updateCamera(dt);
  render();
  requestAnimationFrame(frame);
}

// Physical key -> game action. Prefer event.code so WASD/E and zoom keys keep
// working with non-Latin or alternative OS keyboard layouts.
const KEY_CODE_ACTIONS = {
  KeyW: "w",
  KeyA: "a",
  KeyS: "s",
  KeyD: "d",
  KeyE: "e",
  Digit1: "1",
  Numpad1: "1",
  Space: " ",
  ArrowLeft: "arrowleft",
  ArrowRight: "arrowright",
  ArrowUp: "arrowup",
  ArrowDown: "arrowdown",
  Equal: "+",
  NumpadAdd: "+",
  Minus: "-",
  NumpadSubtract: "-",
};

function keyAction(event) {
  return KEY_CODE_ACTIONS[event.code] || String(event.key || "").toLowerCase();
}

window.addEventListener("keydown", (event) => {
  const key = keyAction(event);
  if (["arrowleft", "arrowright", "arrowup", "arrowdown", " "].includes(key)) event.preventDefault();
  if (key === "+" || key === "=") setZoom(1);
  if (key === "-" || key === "_") setZoom(-1);
  // Torch toggle: ignore auto-repeat so holding 1 doesn't flicker it.
  if ((event.code === "Digit1" || event.code === "Numpad1" || key === "1") && !event.repeat) toggleTorch();
  if ((key === "e" || key === " " || event.code === "Space") && !event.repeat) {
    event.preventDefault();
    // On the chessboard E extends/resets the glowing path instead of using
    // items (the board holds none).
    if (!(key === "e" && tryActivateChessSquare())) interactItem();
  }
  if (KNIGHT_MOVES[key] && playerChessboard()) {
    event.preventDefault();
    if (!event.repeat) jumpKnight(key);
    return;
  }
  keys.add(key);
});

window.addEventListener("keyup", (event) => keys.delete(keyAction(event)));
window.addEventListener("blur", () => keys.clear());
window.addEventListener("resize", resize);

function setZoom(direction) {
  // Step through the manual zoom levels relative to the current target
  // (which may be a fractional auto-fit value).
  if (direction > 0) {
    const next = ZOOM_LEVELS.find((z) => z > camera.zoomTarget + 1e-6);
    if (next !== undefined) camera.zoomTarget = next;
  } else {
    const below = ZOOM_LEVELS.filter((z) => z < camera.zoomTarget - 1e-6);
    camera.zoomTarget = below.length ? below[below.length - 1] : ZOOM_LEVELS[0];
  }
}

async function start() {
  resize();
  try {
    await sheet.decode();
  } catch {
    fail("The tile atlas could not be decoded.");
  }
  try {
    await loadWorld();
  } catch (error) {
    if (!document.getElementById("error").hidden) throw error;
    fail(error.message);
  }
  try {
    await loadCharacter();
  } catch (error) {
    fail(error.message);
  }
  player.x = world.spawn.x;
  player.y = world.spawn.y;

  // Fit the view to the spawn level immediately — no fly-in on load.
  activeLevel = Math.max(0, levelIndexAt(
    player.x + PLAYER_W / 2, player.y + PLAYER_H / 2));
  const startMap = world.maps[activeLevel];
  camera.zoom = camera.zoomTarget = fitZoomFor(startMap);
  camera.x = startMap.x + startMap.w / 2 - viewport.w / camera.zoom / 2;
  camera.y = startMap.y + startMap.h / 2 - viewport.h / camera.zoom / 2;
  recenter = false;
  updateHudLevel();
  updateHudHealth();
  updateHudCarry();

  requestAnimationFrame((time) => {
    lastTime = time;
    requestAnimationFrame(frame);
  });
}

start().catch(() => {}); // fail() already rendered the error overlay
