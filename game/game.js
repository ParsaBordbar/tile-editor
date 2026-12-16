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
};

const player = { x: 0, y: 0, vx: 0, vy: 0 };
const health = { current: MAX_HEALTH, invuln: 0, flash: 0 };
const camera = { x: 0, y: 0, zoom: DEFAULT_ZOOM, zoomTarget: DEFAULT_ZOOM };
let activeLevel = -1;  // index into world.maps
let recenter = false;  // true while gliding to a newly entered level
let collisionDirty = false;

// Character animation: only walk + idle are used for now.
const anims = { walk: {}, idle: {} };
const anim = { facing: "down", moving: false, time: 0 };
const keys = new Set();
let viewport = { w: 0, h: 0, dpr: 1 };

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

  loadPlates(entries);
  buildCollision(entries);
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
  return world.solid[cy * world.width + cx] === 1;
}

function boxBlocked(x, y) {
  const right = x + PLAYER_W - 0.001;
  const bottom = y + PLAYER_H - 0.001;
  return isSolidAt(x, y) || isSolidAt(right, y)
      || isSolidAt(x, bottom) || isSolidAt(right, bottom);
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

function updatePlates() {
  let changed = false;
  for (const plate of world.plates) {
    const pressed = plateTouchesPlayer(plate);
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

function isHazardCell(cx, cy) {
  if (cx < 0 || cy < 0 || cx >= world.width || cy >= world.height) return false;
  const i = cy * world.width + cx;
  for (const name of world.layerOrder) {
    const id = world.layers.get(name).data[i];
    if (id && isHazard(id)) return true;
  }
  return false;
}

// Returns the closest hazard cell touching the player's box (with a small
// margin so solid, spike-covered walls also count when bumped into), or null.
function hazardAtPlayer() {
  const eps = 0.001;
  const left = player.x - HAZARD_MARGIN;
  const top = player.y - HAZARD_MARGIN;
  const right = player.x + PLAYER_W - eps + HAZARD_MARGIN;
  const bottom = player.y + PLAYER_H - eps + HAZARD_MARGIN;
  const x0 = Math.floor(left / CELL);
  const y0 = Math.floor(top / CELL);
  const x1 = Math.floor(right / CELL);
  const y1 = Math.floor(bottom / CELL);
  const pcx = player.x + PLAYER_W / 2;
  const pcy = player.y + PLAYER_H / 2;
  let best = null;
  let bestDist = Infinity;
  for (let cy = y0; cy <= y1; cy++) {
    for (let cx = x0; cx <= x1; cx++) {
      if (!isHazardCell(cx, cy)) continue;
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
    player.x = world.spawn.x;
    player.y = world.spawn.y;
    player.vx = 0;
    player.vy = 0;
    health.current = MAX_HEALTH;
    health.invuln = 1.5;
    anim.facing = "down";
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

  // Pressure plate markers belong to the floor: draw them before the player
  // so the character walks over a plate instead of being covered by it.
  drawPlates(x0, y0, x1, y1);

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

  // Darkness/lighting, then the red damage flash on top.
  renderDarkness(snapX, snapY, scale);
  drawDamageFlash();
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
  viewport.h = window.innerHeight;
  canvas.width = Math.floor(viewport.w * viewport.dpr);
  canvas.height = Math.floor(viewport.h * viewport.dpr);
  canvas.style.width = viewport.w + "px";
  canvas.style.height = viewport.h + "px";
  ctx.imageSmoothingEnabled = false;
  // Keep the active level fitted after a window resize.
  if (activeLevel !== -1) camera.zoomTarget = fitZoomFor(world.maps[activeLevel]);
}

// ---------------------------------------------------------------- main loop

let lastTime = 0;

function frame(time) {
  const dt = Math.min((time - lastTime) / 1000, 0.05);
  lastTime = time;

  let dx = 0;
  let dy = 0;
  if (keys.has("arrowleft") || keys.has("a")) dx -= 1;
  if (keys.has("arrowright") || keys.has("d")) dx += 1;
  if (keys.has("arrowup") || keys.has("w")) dy -= 1;
  if (keys.has("arrowdown") || keys.has("s")) dy += 1;
  if (dx && dy) {
    const inv = Math.SQRT1_2;
    dx *= inv;
    dy *= inv;
  }
  const oldX = player.x;
  const oldY = player.y;
  movePlayer(dx * PLAYER_SPEED * dt, dy * PLAYER_SPEED * dt);
  updatePlates();
  updateHazards(dt);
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

  updateTorchLight(dt);
  updateEmbers(dt);
  updateCamera(dt);
  render();
  requestAnimationFrame(frame);
}

window.addEventListener("keydown", (event) => {
  const key = event.key.toLowerCase();
  if (["arrowleft", "arrowright", "arrowup", "arrowdown", " "].includes(key)) event.preventDefault();
  if (key === "+" || key === "=") setZoom(1);
  if (key === "-" || key === "_") setZoom(-1);
  // Torch toggle: ignore auto-repeat so holding 1 doesn't flicker it.
  if ((event.code === "Digit1" || key === "1") && !event.repeat) toggleTorch();
  keys.add(key);
});

window.addEventListener("keyup", (event) => keys.delete(event.key.toLowerCase()));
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

  requestAnimationFrame((time) => {
    lastTime = time;
    requestAnimationFrame(frame);
  });
}

start().catch(() => {}); // fail() already rendered the error overlay
