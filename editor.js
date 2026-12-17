"use strict";

const $ = (id) => document.getElementById(id);
const map = $("map");
const context = map.getContext("2d");
const cellSize = atlas.cellSize;
const tiles = new Map(atlas.tiles.map((tile) => [tile.id, tile]));
const defaultLayerNames = ["Background", "Ground", "Foreground"];
const visible = new Map(defaultLayerNames.map((name) => [name, true]));
const zoomLevels = [0.5, 0.75, 1, 1.5, 2, 2.5, 3, 4, 6, 8];
const storageKey = "tilework.level.v1";
const undoStack = [];
const redoStack = [];
const toolButtons = [...document.querySelectorAll("[data-tool]")];
const plateModes = new Set(["hold", "toggle", "once"]);
const actionTypes = new Set(["move", "clear", "fill"]);
const ITEM_WEIGHT_MAX = 99;
// Passive effects items can grant on use (kept in sync with game/game.js).
const ITEM_PASSIVES = new Set(["turquoise-glow"]);

const sheet = new Image();
sheet.src = atlasImageData;

let level;
let selected = 1;
let layer = "Ground";
let selectedRotation = 0;
let selectedPlateId = null;
let selectedItemId = null;
let tool = "paint";
let zoom = 2;
let gridVisible = true;
let cursorCell = null;
let stroke = null;
let saveTimer;
let loaded = false;

function emptyLevel(title, width, height) {
  const cells = width * height;
  return {
    version: 1,
    title,
    width,
    height,
    cellSize,
    layerOrder: [...defaultLayerNames],
    layers: Object.fromEntries(defaultLayerNames.map((name) => [name, Array(cells).fill(0)])),
    rotations: Object.fromEntries(defaultLayerNames.map((name) => [name, Array(cells).fill(0)])),
    plates: [],
    items: [],
  };
}

function exampleLevel() {
  const plan = [
    "                    ",
    "  #######           ",
    "  #.....#     ####  ",
    "  #..c..#######..#  ",
    "  #.............k#  ",
    "  #.....#######..#  ",
    "  ####.##     ##.#  ",
    "     #.#   #####.## ",
    "  ####.#####......# ",
    "  #...........c...# ",
    "  #..p.#####......# ",
    "  #....#   #.....s# ",
    "  ######   ######## ",
    "                    ",
  ];
  const result = emptyLevel("First descent", plan[0].length, plan.length);
  const symbols = { c: "Chest", k: "Key", p: "Potion" };
  plan.forEach((row, y) => [...row].forEach((symbol, x) => {
    const index = y * result.width + x;
    if (symbol === " ") return;
    if (symbol === "#") {
      const left = row[x - 1] === "#";
      const right = row[x + 1] === "#";
      const above = plan[y - 1]?.[x] === "#";
      const below = plan[y + 1]?.[x] === "#";
      const wallRow = above ? (below ? 1 : 2) : 0;
      const wallCol = left ? (right ? 1 : 2) : 0;
      result.layers.Ground[index] = 5 + wallRow * 3 + wallCol;
      return;
    }
    result.layers.Ground[index] = symbol === "s"
      ? atlas.tiles.find((tile) => tile.group === "Monster" && tile.name === "Stairs").id
      : (x + 3 * y) % 11 === 0 ? 2 : 1;
    if (symbols[symbol]) {
      result.layers.Foreground[index] = atlas.tiles.find((tile) => tile.name === symbols[symbol]).id;
    }
  }));
  return result;
}

function validatePlates(data, width, height, layerOrder) {
  if (data.plates === undefined) return [];
  if (!Array.isArray(data.plates)) throw Error("The file contains invalid pressure plates.");
  const cell = (value, max) => Number.isInteger(value) && value >= 0 && value < max;
  const ids = new Set();
  const cells = new Set();
  return data.plates.map((plate, index) => {
    const invalid = () => {
      throw Error("Pressure plate #" + (index + 1) + " in this file is invalid.");
    };
    if (!plate || typeof plate !== "object" || Array.isArray(plate)) invalid();
    const id = typeof plate.id === "string" && plate.id.trim() ? plate.id : "plate-" + (index + 1);
    if (ids.has(id)) invalid();
    ids.add(id);
    if (!cell(plate.x, width) || !cell(plate.y, height)) invalid();
    const plateIndex = plate.y * width + plate.x;
    if (cells.has(plateIndex)) invalid();
    cells.add(plateIndex);
    if (!plateModes.has(plate.mode)) invalid();
    const minWeight = plate.minWeight === undefined ? 1 : plate.minWeight;
    if (!Number.isInteger(minWeight) || minWeight < 1 || minWeight > ITEM_WEIGHT_MAX) invalid();
    const action = plate.action;
    if (!action || typeof action !== "object" || Array.isArray(action)) invalid();
    if (!actionTypes.has(action.type) || !layerOrder.includes(action.layer)) invalid();
    if (!cell(action.x, width) || !cell(action.y, height)
        || !Number.isInteger(action.w) || !Number.isInteger(action.h)
        || action.w < 1 || action.h < 1
        || action.x + action.w > width || action.y + action.h > height) invalid();
    if (action.type === "move") {
      if (!Number.isInteger(action.dx) || !Number.isInteger(action.dy)) invalid();
      if (action.x + action.dx < 0 || action.y + action.dy < 0
          || action.x + action.dx + action.w > width
          || action.y + action.dy + action.h > height) invalid();
    }
    if (action.type === "fill") {
      if (!Number.isInteger(action.tile) || !tiles.has(action.tile)) invalid();
      if (!Number.isInteger(action.rotation) || action.rotation < 0 || action.rotation > 3) invalid();
    }
    return {
      id,
      x: plate.x,
      y: plate.y,
      mode: plate.mode,
      minWeight,
      action: {
        type: action.type,
        layer: action.layer,
        x: action.x,
        y: action.y,
        w: action.w,
        h: action.h,
        dx: action.type === "move" ? action.dx : 0,
        dy: action.type === "move" ? action.dy : 0,
        tile: action.type === "fill" ? action.tile : 0,
        rotation: action.type === "fill" ? action.rotation : 0,
      },
    };
  });
}

function validateItems(data, width, height) {
  if (data.items === undefined) return [];
  if (!Array.isArray(data.items)) throw Error("The file contains invalid items.");
  const cell = (value, max) => Number.isInteger(value) && value >= 0 && value < max;
  const ids = new Set();
  const cells = new Set();
  return data.items.map((item, index) => {
    const invalid = () => {
      throw Error("Item #" + (index + 1) + " in this file is invalid.");
    };
    if (!item || typeof item !== "object" || Array.isArray(item)) invalid();
    const id = typeof item.id === "string" && item.id.trim() ? item.id : "item-" + (index + 1);
    if (ids.has(id)) invalid();
    ids.add(id);
    if (!cell(item.x, width) || !cell(item.y, height)) invalid();
    const itemIndex = item.y * width + item.x;
    if (cells.has(itemIndex)) invalid();
    cells.add(itemIndex);
    if (!Number.isInteger(item.tile) || !tiles.has(item.tile)) invalid();
    const weight = item.weight === undefined ? 1 : item.weight;
    if (!Number.isInteger(weight) || weight < 1 || weight > ITEM_WEIGHT_MAX) invalid();
    if (item.passive !== undefined
        && (typeof item.passive !== "string" || !ITEM_PASSIVES.has(item.passive))) invalid();
    return item.passive === undefined
      ? { id, x: item.x, y: item.y, tile: item.tile, weight }
      : { id, x: item.x, y: item.y, tile: item.tile, weight, passive: item.passive };
  });
}

function validate(data) {
  const dimension = (size) => Number.isInteger(size) && size >= 1 && size <= 128;
  if (!data || data.version !== 1 || data.cellSize !== cellSize || typeof data.title !== "string"
      || !dimension(data.width) || !dimension(data.height)) {
    throw Error("Choose a Tilework JSON file with a map up to 128 × 128.");
  }
  const isLegacy = !Array.isArray(data.layerOrder)
    && Array.isArray(data.layers?.terrain) && Array.isArray(data.layers?.objects);
  const layerOrder = isLegacy ? [...defaultLayerNames] : data.layerOrder;
  const validName = (name) => typeof name === "string" && name.trim() === name
    && name.length > 0 && name.length <= 40;
  if (!Array.isArray(layerOrder) || !layerOrder.length || layerOrder.some((name) => !validName(name))
      || new Set(layerOrder.map((name) => name.toLowerCase())).size !== layerOrder.length) {
    throw Error("The file contains invalid or duplicate layer names.");
  }
  if (!isLegacy && data.rotations !== undefined
      && (!data.rotations || typeof data.rotations !== "object" || Array.isArray(data.rotations))) {
    throw Error("The file contains invalid tile rotations.");
  }
  const cells = data.width * data.height;
  const layers = Object.create(null);
  const rotations = Object.create(null);
  if (isLegacy) {
    layers.Background = Array(cells).fill(0);
    layers.Ground = data.layers.terrain;
    layers.Foreground = data.layers.objects;
  } else {
    if (!data.layers || Object.keys(data.layers).length !== layerOrder.length
        || layerOrder.some((name) => !Object.hasOwn(data.layers, name))) {
      throw Error("The file contains an invalid tile or layer size.");
    }
    for (const name of layerOrder) layers[name] = data.layers[name];
  }
  for (const name of layerOrder) {
    const tileIds = layers[name];
    if (!Array.isArray(tileIds) || tileIds.length !== cells
        || tileIds.some((id) => id !== 0 && !tiles.has(id))) {
      throw Error("The file contains an invalid tile or layer size.");
    }
    const turns = !isLegacy && data.rotations && Object.hasOwn(data.rotations, name)
      ? data.rotations[name]
      : Array(cells).fill(0);
    if (!Array.isArray(turns) || turns.length !== cells
        || turns.some((rotation) => !Number.isInteger(rotation) || rotation < 0 || rotation > 3)) {
      throw Error("The file contains invalid tile rotations.");
    }
    rotations[name] = turns;
  }
  return {
    ...emptyLevel(data.title.slice(0, 80), data.width, data.height),
    layerOrder: [...layerOrder],
    layers,
    rotations,
    plates: validatePlates(data, data.width, data.height, layerOrder),
    items: validateItems(data, data.width, data.height),
  };
}

function initialLevel() {
  try {
    const saved = localStorage.getItem(storageKey);
    if (saved) return validate(JSON.parse(saved));
  } catch {
    // Local storage can be disabled or contain an outdated level.
  }
  return exampleLevel();
}

function persist() {
  try {
    localStorage.setItem(storageKey, JSON.stringify(level));
  } catch {
    // JSON downloads remain available when local storage is disabled.
  }
}

function copyLevel() {
  return {
    ...level,
    layerOrder: [...level.layerOrder],
    layers: Object.fromEntries(level.layerOrder.map((name) => [name, [...level.layers[name]]])),
    rotations: Object.fromEntries(level.layerOrder.map((name) => [name, [...level.rotations[name]]])),
    plates: level.plates.map((plate) => ({ ...plate, action: { ...plate.action } })),
    items: level.items.map((item) => ({ ...item })),
  };
}

function updateHistory() {
  $("undo").disabled = !undoStack.length;
  $("redo").disabled = !redoStack.length;
}

function remember(previous) {
  undoStack.push(previous);
  if (undoStack.length > 60) undoStack.shift();
  redoStack.length = 0;
  updateHistory();
  persist();
}

function travel(from, to, message) {
  finishStroke();
  if (!from.length) return;
  to.push(copyLevel());
  level = from.pop();
  syncLevel();
  persist();
  notice(message);
}

function replaceLevel(next, message) {
  finishStroke();
  const previous = copyLevel();
  level = next;
  selectedPlateId = null;
  selectedItemId = null;
  remember(previous);
  syncLevel();
  notice(message);
}

function notice(message) {
  $("notice").textContent = message;
}

function drawTile(ctx, tile, x, y, width, height, rotation = 0) {
  const [sx, sy, sw, sh] = tile.rect;
  const drawWidth = width ?? sw;
  const drawHeight = height ?? sh;
  if (!rotation) {
    ctx.drawImage(sheet, sx, sy, sw, sh, x, y, drawWidth, drawHeight);
    return;
  }
  ctx.save();
  ctx.translate(x + drawWidth / 2, y + drawHeight / 2);
  ctx.rotate(rotation * Math.PI / 2);
  ctx.drawImage(sheet, sx, sy, sw, sh, -drawWidth / 2, -drawHeight / 2, drawWidth, drawHeight);
  ctx.restore();
}

function drawItemTiles(ctx) {
  for (const item of level.items) {
    const tile = tiles.get(item.tile);
    if (tile) drawTile(ctx, tile, item.x * cellSize, item.y * cellSize);
  }
}

function drawMap(ctx, names) {
  ctx.clearRect(0, 0, ctx.canvas.width, ctx.canvas.height);
  ctx.imageSmoothingEnabled = false;
  for (const name of names) {
    level.layers[name].forEach((id, index) => {
      if (!id) return;
      drawTile(
        ctx,
        tiles.get(id),
        index % level.width * cellSize,
        Math.floor(index / level.width) * cellSize,
        undefined,
        undefined,
        level.rotations[name][index],
      );
    });
  }
  drawItemTiles(ctx);
}

function drawPlateOverlays() {
  const cell = cellSize;
  const selectedPlate = findSelectedPlate();
  for (const plate of level.plates) {
    const x = plate.x * cell;
    const y = plate.y * cell;
    const isSelected = plate === selectedPlate;
    context.save();
    context.lineWidth = 1;
    context.fillStyle = isSelected ? "#ffd4794d" : "#7fd3ff2e";
    context.strokeStyle = isSelected ? "#ffd479" : "#7fd3ff";
    context.fillRect(x + 3, y + 3, cell - 6, cell - 6);
    context.strokeRect(x + 1.5, y + 1.5, cell - 3, cell - 3);
    context.restore();
  }
  if (!selectedPlate) return;
  const { action } = selectedPlate;
  const x = action.x * cell;
  const y = action.y * cell;
  const w = action.w * cell;
  const h = action.h * cell;
  context.save();
  context.lineWidth = 1;
  context.setLineDash([4, 3]);
  context.fillStyle = "#b7a9ff24";
  context.strokeStyle = "#b7a9ff";
  context.fillRect(x, y, w, h);
  context.strokeRect(x + 0.5, y + 0.5, w - 1, h - 1);
  if (action.type === "move") {
    const dx = action.dx * cell;
    const dy = action.dy * cell;
    context.setLineDash([]);
    context.strokeStyle = "#7fd3ff";
    context.strokeRect(x + dx + 0.5, y + dy + 0.5, w - 1, h - 1);
    context.beginPath();
    context.moveTo(x + w / 2, y + h / 2);
    context.lineTo(x + w / 2 + dx, y + h / 2 + dy);
    context.stroke();
  }
  context.restore();
}

function drawItemOverlays() {
  const selectedItem = findSelectedItem();
  for (const item of level.items) {
    const x = item.x * cellSize;
    const y = item.y * cellSize;
    const isSelected = item === selectedItem;
    context.save();
    context.lineWidth = 1;
    if (isSelected) {
      context.fillStyle = "#ffd47924";
      context.fillRect(x + 2, y + 2, cellSize - 4, cellSize - 4);
    }
    context.strokeStyle = isSelected ? "#ffd479" : "#7fd3ff";
    context.strokeRect(x + 1.5, y + 1.5, cellSize - 3, cellSize - 3);
    context.fillStyle = "rgba(10, 12, 18, 0.82)";
    context.fillRect(x + 1, y + 1, 12, 10);
    context.fillStyle = isSelected ? "#ffd479" : "#7fd3ff";
    context.font = "8px ui-monospace, monospace";
    context.textAlign = "center";
    context.textBaseline = "middle";
    context.fillText(String(item.weight), x + 7, y + 6);
    if (item.passive) {
      // Turquoise dot marks items that grant a passive effect.
      context.fillStyle = "#40e0d0";
      context.beginPath();
      context.arc(x + cellSize - 4, y + 4, 2.5, 0, Math.PI * 2);
      context.fill();
    }
    context.restore();
  }
}

function renderMap() {
  if (!loaded) return;
  drawMap(context, level.layerOrder.filter((name) => visible.get(name) !== false));
  drawPlateOverlays();
  drawItemOverlays();
}

function updateScale() {
  const cell = zoom * cellSize;
  $("board").style.setProperty("--cell", cell + "px");
  $("column-ruler").style.setProperty("--cell", cell + "px");
  $("row-ruler").style.setProperty("--cell", cell + "px");
  map.style.width = level.width * cell + "px";
  map.style.height = level.height * cell + "px";
  $("zoom-label").textContent = Math.round(zoom * 100) + "%";
  $("zoom-out").disabled = zoom <= zoomLevels[0];
  $("zoom-in").disabled = zoom >= zoomLevels.at(-1);
  showCursor(cursorCell);
}

function fitMap() {
  const viewport = $("viewport");
  const padding = getComputedStyle(viewport);
  const w = viewport.clientWidth - parseFloat(padding.paddingLeft) - parseFloat(padding.paddingRight) - 24;
  const h = viewport.clientHeight - parseFloat(padding.paddingTop) - parseFloat(padding.paddingBottom) - 24;
  const fitted = Math.min(w / map.width, h / map.height, 4);
  zoom = Math.max(0.125, Math.floor(fitted * 8) / 8);
  updateScale();
  viewport.scrollLeft = 0;
  viewport.scrollTop = 0;
}

function renderRulers() {
  for (const [id, length] of [["column-ruler", level.width], ["row-ruler", level.height]]) {
    $(id).replaceChildren(...Array.from({ length }, (_, i) => {
      const tick = document.createElement("span");
      if (i % 5 === 0) tick.textContent = i;
      return tick;
    }));
  }
}

function syncLevel() {
  if ($("level-name").value !== level.title) $("level-name").value = level.title;
  const size = $("resize-form").elements;
  size.width.value = level.width;
  size.height.value = level.height;
  $("map-size").textContent = level.width + " × " + level.height;
  map.width = level.width * cellSize;
  map.height = level.height * cellSize;
  if (!level.layerOrder.includes(layer)) layer = level.layerOrder.at(-1);
  for (const name of [...visible.keys()]) {
    if (!level.layerOrder.includes(name)) visible.delete(name);
  }
  for (const name of level.layerOrder) {
    if (!visible.has(name)) visible.set(name, true);
  }
  showCursor(null);
  if (!findSelectedPlate()) selectedPlateId = null;
  if (!findSelectedItem()) selectedItemId = null;
  renderLayers();
  renderPlatePanel();
  renderItemPanel();
  renderRulers();
  updateScale();
  renderMap();
  updateHistory();
}

function drawThumbnail(canvas, tile, padding, rotation = 0) {
  const ctx = canvas.getContext("2d");
  ctx.clearRect(0, 0, canvas.width, canvas.height);
  if (!loaded) return;
  const [, , width, height] = tile.rect;
  const available = Math.min(canvas.width, canvas.height) - padding * 2;
  const maxScale = available / Math.max(width, height);
  const scale = maxScale >= 1 ? Math.floor(maxScale) : maxScale;
  ctx.imageSmoothingEnabled = false;
  const w = Math.floor(width * scale);
  const h = Math.floor(height * scale);
  drawTile(ctx, tile, Math.floor((canvas.width - w) / 2), Math.floor((canvas.height - h) / 2), w, h, rotation);
}

function renderSelection() {
  const tile = tiles.get(selected);
  const [, , width, height] = tile.source ?? tile.rect;
  $("selected-name").textContent = tile.name;
  $("selected-meta").textContent = tile.group + " · #" + tile.id + " · " + width + " × " + height
    + " · " + selectedRotation * 90 + "°";
  drawThumbnail($("tile-preview"), tile, 6, selectedRotation);
  for (const button of $("tile-list").querySelectorAll("button")) {
    button.setAttribute("aria-pressed", Number(button.dataset.id) === selected);
  }
}

function renderPalette() {
  const group = $("tileset-group").value;
  const search = $("tile-search").value.trim().toLowerCase();
  const items = atlas.tiles.filter((tile) => (!group || tile.group === group)
    && (!search || (tile.group + " " + tile.name + " #" + tile.id).toLowerCase().includes(search)));
  const buttons = items.map((tile) => {
    const button = document.createElement("button");
    button.dataset.id = tile.id;
    button.title = tile.group + " · " + tile.name + " (#" + tile.id + ")";
    button.setAttribute("aria-label", button.title);
    const thumbnail = document.createElement("canvas");
    thumbnail.width = thumbnail.height = 32;
    thumbnail.setAttribute("aria-hidden", "true");
    drawThumbnail(thumbnail, tile, 0);
    button.append(thumbnail);
    return button;
  });
  $("tile-count").textContent = items.length + " / " + tiles.size;
  if (!buttons.length) {
    const empty = document.createElement("p");
    empty.className = "empty";
    empty.textContent = "No tiles match your search.";
    buttons.push(empty);
  }
  $("tile-list").replaceChildren(...buttons);
  renderSelection();
}

function setTool(next) {
  tool = next;
  for (const button of toolButtons) button.setAttribute("aria-pressed", button.dataset.tool === tool);
  notice({
    paint: "Drag to paint",
    erase: "Drag to erase",
    fill: "Click an area to fill it",
    pick: "Click a tile to sample it",
    plate: "Click a cell to add or select a pressure plate",
    item: "Click a cell to add or select a carryable item",
  }[next]);
}

function setLayer(next) {
  if (!level.layerOrder.includes(next)) return;
  layer = next;
  renderLayers();
}

function renderLayers() {
  const list = $("layers");
  if (!list || !level) return;
  list.replaceChildren(...[...level.layerOrder].reverse().map((name) => {
    const index = level.layerOrder.indexOf(name);
    const row = document.createElement("div");
    row.className = "layer";
    row.setAttribute("role", "listitem");
    const select = document.createElement("button");
    select.dataset.layer = name;
    select.setAttribute("aria-pressed", name === layer);
    select.setAttribute("aria-label", "Select " + name + " layer");
    select.textContent = name;
    const visibilityButton = document.createElement("button");
    visibilityButton.dataset.visible = name;
    visibilityButton.setAttribute("aria-label", name + " visibility");
    visibilityButton.setAttribute("aria-pressed", visible.get(name) !== false);
    visibilityButton.title = "Toggle " + name + " visibility";
    visibilityButton.textContent = visible.get(name) !== false ? "◉" : "○";
    const moveUp = document.createElement("button");
    moveUp.dataset.moveLayer = "up";
    moveUp.dataset.name = name;
    moveUp.setAttribute("aria-label", "Move " + name + " toward foreground");
    moveUp.disabled = index === level.layerOrder.length - 1;
    moveUp.textContent = "↑";
    const moveDown = document.createElement("button");
    moveDown.dataset.moveLayer = "down";
    moveDown.dataset.name = name;
    moveDown.setAttribute("aria-label", "Move " + name + " toward background");
    moveDown.disabled = index === 0;
    moveDown.textContent = "↓";
    row.append(select, visibilityButton, moveUp, moveDown);
    return row;
  }));
  $("layer-name").value = layer;
  $("delete-layer").disabled = level.layerOrder.length === 1;
  $("layer-order").textContent = "Top to bottom";
}

function findSelectedPlate() {
  return selectedPlateId
    ? level.plates.find((plate) => plate.id === selectedPlateId) || null
    : null;
}

function findPlateAt(x, y) {
  return level.plates.find((plate) => plate.x === x && plate.y === y) || null;
}

function nextPlateId() {
  let number = level.plates.length + 1;
  while (level.plates.some((plate) => plate.id === "plate-" + number)) number += 1;
  return "plate-" + number;
}

function renderPlatePanel() {
  const plate = findSelectedPlate();
  $("plate-empty").hidden = !!plate;
  $("plate-editor").hidden = !plate;
  if (!plate) return;
  const { action } = plate;
  $("plate-summary").textContent = "Cell X " + plate.x + " · Y " + plate.y;
  $("plate-mode").value = plate.mode;
  $("plate-min-weight").value = plate.minWeight;
  $("plate-action").value = action.type;
  const layerSelect = $("plate-layer");
  layerSelect.replaceChildren(...level.layerOrder.map((name) => new Option(name, name)));
  layerSelect.value = action.layer;
  const xField = $("plate-x");
  const yField = $("plate-y");
  const wField = $("plate-w");
  const hField = $("plate-h");
  xField.max = level.width - action.w;
  yField.max = level.height - action.h;
  wField.max = level.width - action.x;
  hField.max = level.height - action.y;
  xField.value = action.x;
  yField.value = action.y;
  wField.value = action.w;
  hField.value = action.h;
  $("plate-move-fields").hidden = action.type !== "move";
  const dxField = $("plate-dx");
  const dyField = $("plate-dy");
  dxField.min = -action.x;
  dxField.max = level.width - action.x - action.w;
  dyField.min = -action.y;
  dyField.max = level.height - action.y - action.h;
  dxField.value = action.dx;
  dyField.value = action.dy;
  $("plate-fill-fields").hidden = action.type !== "fill";
  const tile = tiles.get(action.tile);
  $("plate-tile-label").textContent = tile
    ? "Tile: " + tile.name + " (#" + tile.id + ") · " + action.rotation * 90 + "°"
    : "Choose a tile to place.";
}

function editPlate(mutator, message) {
  const plate = findSelectedPlate();
  if (!plate) return;
  const previous = copyLevel();
  mutator(plate);
  remember(previous);
  renderPlatePanel();
  renderMap();
  if (message) notice(message);
}

function integerInRange(value, min, max) {
  const number = Math.round(Number(value));
  return Number.isFinite(number) ? Math.min(max, Math.max(min, number)) : min;
}

function selectPlateAt(cell) {
  let plate = findPlateAt(cell.x, cell.y);
  if (!plate) {
    const previous = copyLevel();
    plate = {
      id: nextPlateId(),
      x: cell.x,
      y: cell.y,
      mode: "toggle",
      minWeight: 1,
      action: {
        type: "clear",
        layer,
        x: cell.x,
        y: cell.y,
        w: 1,
        h: 1,
        dx: 0,
        dy: 0,
        tile: selected,
        rotation: selectedRotation,
      },
    };
    level.plates.push(plate);
    selectedPlateId = plate.id;
    remember(previous);
    renderPlatePanel();
    renderMap();
    notice("Pressure plate added at " + cell.x + ", " + cell.y);
    return;
  }
  selectedPlateId = plate.id;
  renderPlatePanel();
  renderMap();
  notice("Pressure plate selected at " + cell.x + ", " + cell.y);
}

function findSelectedItem() {
  return selectedItemId
    ? level.items.find((item) => item.id === selectedItemId) || null
    : null;
}

function findItemAt(x, y) {
  return level.items.find((item) => item.x === x && item.y === y) || null;
}

function nextItemId() {
  let number = level.items.length + 1;
  while (level.items.some((item) => item.id === "item-" + number)) number += 1;
  return "item-" + number;
}

function renderItemPanel() {
  const item = findSelectedItem();
  $("item-empty").hidden = !!item;
  $("item-editor").hidden = !item;
  if (!item) return;
  const tile = tiles.get(item.tile);
  $("item-summary").textContent = "Cell X " + item.x + " · Y " + item.y;
  $("item-tile-label").textContent = tile
    ? "Tile: " + tile.name + " (#" + tile.id + ")"
    : "Choose a tile for this item.";
  $("item-weight").value = item.weight;
  $("item-passive").value = item.passive ?? "";
}

function editItem(mutator, message) {
  const item = findSelectedItem();
  if (!item) return;
  const previous = copyLevel();
  mutator(item);
  remember(previous);
  renderItemPanel();
  renderMap();
  if (message) notice(message);
}

function selectItemAt(cell) {
  let item = findItemAt(cell.x, cell.y);
  if (!item) {
    const previous = copyLevel();
    item = {
      id: nextItemId(),
      x: cell.x,
      y: cell.y,
      tile: selected,
      weight: 1,
    };
    level.items.push(item);
    selectedItemId = item.id;
    remember(previous);
    renderItemPanel();
    renderMap();
    notice("Item added at " + cell.x + ", " + cell.y);
    return;
  }
  selectedItemId = item.id;
  renderItemPanel();
  renderMap();
  notice("Item selected at " + cell.x + ", " + cell.y);
}

function addLayer() {
  const name = $("layer-name").value.trim();
  if (!name || name.length > 40 || level.layerOrder.some((entry) => entry.toLowerCase() === name.toLowerCase())) {
    notice("Enter a unique layer name of 1–40 characters.");
    return;
  }
  const previous = copyLevel();
  level.layerOrder.push(name);
  level.layers = Object.fromEntries([
    ...level.layerOrder.slice(0, -1).map((entry) => [entry, level.layers[entry]]),
    [name, Array(level.width * level.height).fill(0)],
  ]);
  level.rotations = Object.fromEntries([
    ...level.layerOrder.slice(0, -1).map((entry) => [entry, level.rotations[entry]]),
    [name, Array(level.width * level.height).fill(0)],
  ]);
  visible.set(name, true);
  layer = name;
  remember(previous);
  syncLevel();
  notice(name + " layer added");
}

function renameLayer() {
  const name = $("layer-name").value.trim();
  if (!name || name.length > 40 || level.layerOrder.some((entry) => entry !== layer
      && entry.toLowerCase() === name.toLowerCase())) {
    notice("Enter a unique layer name of 1–40 characters.");
    return;
  }
  if (name === layer) return;
  const previous = copyLevel();
  const renamedLayers = Object.fromEntries(level.layerOrder.map((entry) => [
    entry === layer ? name : entry,
    level.layers[entry],
  ]));
  const renamedRotations = Object.fromEntries(level.layerOrder.map((entry) => [
    entry === layer ? name : entry,
    level.rotations[entry],
  ]));
  const wasVisible = visible.get(layer) !== false;
  visible.delete(layer);
  visible.set(name, wasVisible);
  level.layerOrder = level.layerOrder.map((entry) => entry === layer ? name : entry);
  level.layers = renamedLayers;
  level.rotations = renamedRotations;
  level.plates = level.plates.map((plate) => plate.action.layer === layer
    ? { ...plate, action: { ...plate.action, layer: name } }
    : plate);
  layer = name;
  remember(previous);
  syncLevel();
  notice("Layer renamed");
}

function deleteLayer() {
  if (level.layerOrder.length === 1) return;
  const previous = copyLevel();
  const deleted = layer;
  level.layerOrder = level.layerOrder.filter((name) => name !== deleted);
  delete level.layers[deleted];
  delete level.rotations[deleted];
  const fallback = level.layerOrder.at(-1);
  level.plates = level.plates.map((plate) => plate.action.layer === deleted
    ? { ...plate, action: { ...plate.action, layer: fallback } }
    : plate);
  visible.delete(deleted);
  layer = level.layerOrder.at(-1);
  remember(previous);
  syncLevel();
  notice(deleted + " layer deleted");
}

function moveLayer(name, direction) {
  const index = level.layerOrder.indexOf(name);
  const target = direction === "up" ? index + 1 : index - 1;
  if (index < 0 || target < 0 || target >= level.layerOrder.length) return;
  const previous = copyLevel();
  [level.layerOrder[index], level.layerOrder[target]] = [level.layerOrder[target], level.layerOrder[index]];
  remember(previous);
  syncLevel();
  notice(name + " layer reordered");
}

function selectTile(id, automaticLayer) {
  selected = id;
  if (automaticLayer) {
    const preferredLayer = tiles.get(id).kind === "object" ? "Foreground" : "Ground";
    if (level.layerOrder.includes(preferredLayer)) setLayer(preferredLayer);
  }
  setTool("paint");
  renderSelection();
}

function rotateSelected(direction = 1) {
  selectedRotation = (selectedRotation + direction + 4) % 4;
  renderSelection();
  notice("Brush rotation: " + selectedRotation * 90 + "°");
}

function toggleGrid() {
  gridVisible = !gridVisible;
  $("grid").hidden = !gridVisible;
  $("grid-toggle").setAttribute("aria-pressed", gridVisible);
}

function showCursor(cell) {
  cursorCell = cell;
  const box = $("cursor");
  box.hidden = !cell;
  if (cell) {
    box.style.left = cell.x * zoom * cellSize + "px";
    box.style.top = cell.y * zoom * cellSize + "px";
  }
  $("position").textContent = cell ? "X " + cell.x + "  Y " + cell.y : "X —  Y —";
}

function pointerCell(event) {
  const bounds = map.getBoundingClientRect();
  const x = Math.floor((event.clientX - bounds.left) / bounds.width * level.width);
  const y = Math.floor((event.clientY - bounds.top) / bounds.height * level.height);
  return x >= 0 && y >= 0 && x < level.width && y < level.height ? { x, y } : null;
}

function canEdit() {
  if (visible.get(layer) !== false) return true;
  notice("Show the " + layer + " layer to edit it.");
  return false;
}

function fill(cell) {
  const data = level.layers[layer];
  const turns = level.rotations[layer];
  const start = cell.y * level.width + cell.x;
  const current = data[start];
  if (current === selected && turns[start] === selectedRotation) return;
  const previous = copyLevel();
  const pending = [start];
  const visited = new Uint8Array(data.length);
  function visit(index) {
    if (visited[index] || data[index] !== current) return;
    visited[index] = 1;
    data[index] = selected;
    turns[index] = selectedRotation;
    pending.push(index);
  }
  visit(start);
  while (pending.length) {
    const index = pending.pop();
    const x = index % level.width;
    if (x > 0) visit(index - 1);
    if (x < level.width - 1) visit(index + 1);
    if (index >= level.width) visit(index - level.width);
    if (index < data.length - level.width) visit(index + level.width);
  }
  remember(previous);
  renderMap();
}

function pick(cell) {
  const index = cell.y * level.width + cell.x;
  const order = [layer, ...[...level.layerOrder].reverse().filter((name) => name !== layer)];
  for (const name of order) {
    const id = visible.get(name) !== false ? level.layers[name][index] : 0;
    if (!id) continue;
    const tile = tiles.get(id);
    $("tile-search").value = "";
    $("tileset-group").value = tile.group;
    setLayer(name);
    selectTile(id, false);
    selectedRotation = level.rotations[name][index];
    renderPalette();
    $("tile-list").querySelector('[aria-pressed="true"]')?.scrollIntoView({ block: "nearest" });
    notice("Picked " + tile.name);
    return;
  }
  notice("No tile in this cell.");
}

function paintLine(from, to, operation) {
  let { x, y } = from;
  const dx = Math.abs(to.x - x);
  const dy = -Math.abs(to.y - y);
  const stepX = Math.sign(to.x - x);
  const stepY = Math.sign(to.y - y);
  let error = dx + dy;
  const data = level.layers[operation.layer];
  const turns = level.rotations[operation.layer];
  while (true) {
    const index = y * level.width + x;
    if (data[index] !== operation.id || turns[index] !== operation.rotation) {
      data[index] = operation.id;
      turns[index] = operation.rotation;
      operation.changed = true;
    }
    if (x === to.x && y === to.y) break;
    const twice = 2 * error;
    if (twice >= dy) { error += dy; x += stepX; }
    if (twice <= dx) { error += dx; y += stepY; }
  }
  renderMap();
}

function finishStroke() {
  if (!stroke) return;
  const completed = stroke;
  stroke = null;
  if (map.hasPointerCapture(completed.pointerId)) map.releasePointerCapture(completed.pointerId);
  if (completed.changed) remember(completed.previous);
}

function useTool(cell, activeTool, pointerId) {
  if (activeTool === "pick") return pick(cell);
  if (activeTool === "plate") return selectPlateAt(cell);
  if (activeTool === "item") return selectItemAt(cell);
  if (!canEdit()) return;
  if (activeTool === "fill") return fill(cell);
  const operation = {
    layer,
    id: activeTool === "erase" ? 0 : selected,
    rotation: activeTool === "erase" ? 0 : selectedRotation,
    changed: false,
    previous: copyLevel(),
  };
  paintLine(cell, cell, operation);
  if (pointerId === undefined) {
    if (operation.changed) remember(operation.previous);
    return;
  }
  stroke = { ...operation, cell, pointerId };
  map.setPointerCapture(pointerId);
}

function fitPlateToMap(plate, width, height) {
  const action = { ...plate.action };
  action.w = Math.max(1, Math.min(action.w, width));
  action.h = Math.max(1, Math.min(action.h, height));
  action.x = Math.max(0, Math.min(action.x, width - action.w));
  action.y = Math.max(0, Math.min(action.y, height - action.h));
  if (action.type === "move") {
    action.dx = Math.max(-action.x, Math.min(action.dx, width - action.x - action.w));
    action.dy = Math.max(-action.y, Math.min(action.dy, height - action.y - action.h));
  }
  return { ...plate, action };
}

function resizeMap(width, height) {
  if (width === level.width && height === level.height) return;
  const next = emptyLevel(level.title, width, height);
  next.layerOrder = [...level.layerOrder];
  next.layers = Object.fromEntries(level.layerOrder.map((name) => [name, Array(width * height).fill(0)]));
  next.rotations = Object.fromEntries(level.layerOrder.map((name) => [name, Array(width * height).fill(0)]));
  next.plates = level.plates
    .filter((plate) => plate.x < width && plate.y < height)
    .map((plate) => fitPlateToMap(plate, width, height));
  next.items = level.items
    .filter((item) => item.x < width && item.y < height)
    .map((item) => ({ ...item }));
  for (const name of level.layerOrder) {
    for (let y = 0; y < Math.min(height, level.height); y++) {
      for (let x = 0; x < Math.min(width, level.width); x++) {
        const from = y * level.width + x;
        const to = y * width + x;
        next.layers[name][to] = level.layers[name][from];
        next.rotations[name][to] = level.rotations[name][from];
      }
    }
  }
  replaceLevel(next, "Map resized");
  fitMap();
}

function download(blob, filename) {
  const url = URL.createObjectURL(blob);
  const link = document.createElement("a");
  link.href = url;
  link.download = filename;
  document.body.append(link);
  link.click();
  link.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

function downloadJSON(data, filename) {
  download(new Blob([JSON.stringify(data, null, 2) + "\n"], { type: "application/json" }), filename);
}

function filename() {
  return level.title.trim().replace(/[^\p{L}\p{N}_-]+/gu, "-").replace(/^-+|-+$/g, "") || "level";
}

function changeZoom(direction) {
  const next = direction > 0 ? zoomLevels.find((step) => step > zoom) : zoomLevels.findLast((step) => step < zoom);
  if (next !== undefined) {
    zoom = next;
    updateScale();
  }
}

function init() {
  level = initialLevel();
  const collections = $("tileset-group");
  const groups = [...new Set(atlas.tiles.map((tile) => tile.group))];
  const sourceGroups = new Set(atlas.tiles.filter((tile) => tile.source).map((tile) => tile.group));
  collections.append(new Option("All tiles", ""));
  for (const [label, isSource] of [["Original tiles", false], ["Cave Noire", true]]) {
    const section = document.createElement("optgroup");
    section.label = label;
    const options = groups.filter((group) => sourceGroups.has(group) === isSource);
    section.append(...options.map((group) => new Option(group, group)));
    collections.append(section);
  }
  collections.value = "Monster";
  syncLevel();
  renderPalette();
  fitMap();
}

$("tileset-group").addEventListener("change", renderPalette);
$("tile-search").addEventListener("input", renderPalette);
$("tile-list").addEventListener("click", (event) => {
  const button = event.target.closest("button[data-id]");
  if (button) selectTile(Number(button.dataset.id), true);
});
for (const button of toolButtons) button.addEventListener("click", () => setTool(button.dataset.tool));
$("layers").addEventListener("click", (event) => {
  const button = event.target.closest("button");
  if (!button) return;
  if (button.dataset.layer) {
    setLayer(button.dataset.layer);
  } else if (button.dataset.visible) {
    const name = button.dataset.visible;
    visible.set(name, visible.get(name) === false);
    renderLayers();
    renderMap();
  } else if (button.dataset.moveLayer) {
    moveLayer(button.dataset.name, button.dataset.moveLayer);
  }
});
$("add-layer").addEventListener("click", addLayer);
$("rename-layer").addEventListener("click", renameLayer);
$("delete-layer").addEventListener("click", deleteLayer);
$("rotate-left").addEventListener("click", () => rotateSelected(-1));
$("rotate-right").addEventListener("click", () => rotateSelected(1));
$("reset-rotation").addEventListener("click", () => {
  selectedRotation = 0;
  renderSelection();
  notice("Brush rotation reset");
});

$("plate-mode").addEventListener("change", (event) => {
  editPlate((plate) => { plate.mode = event.target.value; }, "Plate trigger updated");
});
$("plate-action").addEventListener("change", (event) => {
  const type = event.target.value;
  editPlate((plate) => {
    plate.action.type = type;
    if (type === "fill" && !tiles.has(plate.action.tile)) {
      plate.action.tile = selected;
      plate.action.rotation = selectedRotation;
    }
  }, "Plate action updated");
});
$("plate-layer").addEventListener("change", (event) => {
  editPlate((plate) => { plate.action.layer = event.target.value; }, "Plate target layer updated");
});
$("plate-x").addEventListener("change", (event) => {
  editPlate((plate) => {
    plate.action.x = integerInRange(event.target.value, 0, level.width - plate.action.w);
  }, "Plate target moved");
});
$("plate-y").addEventListener("change", (event) => {
  editPlate((plate) => {
    plate.action.y = integerInRange(event.target.value, 0, level.height - plate.action.h);
  }, "Plate target moved");
});
$("plate-w").addEventListener("change", (event) => {
  editPlate((plate) => {
    plate.action.w = integerInRange(event.target.value, 1, level.width - plate.action.x);
  }, "Plate target resized");
});
$("plate-h").addEventListener("change", (event) => {
  editPlate((plate) => {
    plate.action.h = integerInRange(event.target.value, 1, level.height - plate.action.y);
  }, "Plate target resized");
});
$("plate-dx").addEventListener("change", (event) => {
  editPlate((plate) => {
    const { action } = plate;
    action.dx = integerInRange(event.target.value, -action.x, level.width - action.x - action.w);
  }, "Plate movement updated");
});
$("plate-dy").addEventListener("change", (event) => {
  editPlate((plate) => {
    const { action } = plate;
    action.dy = integerInRange(event.target.value, -action.y, level.height - action.y - action.h);
  }, "Plate movement updated");
});
$("plate-use-tile").addEventListener("click", () => {
  editPlate((plate) => {
    plate.action.type = "fill";
    plate.action.tile = selected;
    plate.action.rotation = selectedRotation;
  }, "Plate fill tile set to the selected tile");
});
$("plate-delete").addEventListener("click", () => {
  const plate = findSelectedPlate();
  if (!plate) return;
  const previous = copyLevel();
  level.plates = level.plates.filter((entry) => entry !== plate);
  selectedPlateId = null;
  remember(previous);
  syncLevel();
  notice("Pressure plate removed");
});

$("plate-min-weight").addEventListener("change", (event) => {
  editPlate((plate) => {
    plate.minWeight = integerInRange(event.target.value, 1, ITEM_WEIGHT_MAX);
  }, "Plate weight updated");
});

$("item-weight").addEventListener("change", (event) => {
  editItem((item) => {
    item.weight = integerInRange(event.target.value, 1, ITEM_WEIGHT_MAX);
  }, "Item weight updated");
});

$("item-passive").addEventListener("change", (event) => {
  editItem((item) => {
    if (event.target.value) item.passive = event.target.value;
    else delete item.passive;
  }, "Item passive effect updated");
});

$("item-use-tile").addEventListener("click", () => {
  editItem((item) => {
    item.tile = selected;
  }, "Item tile set to the selected tile");
});

$("item-delete").addEventListener("click", () => {
  const item = findSelectedItem();
  if (!item) return;
  const previous = copyLevel();
  level.items = level.items.filter((entry) => entry !== item);
  selectedItemId = null;
  remember(previous);
  syncLevel();
  notice("Item removed");
});

map.addEventListener("pointerdown", (event) => {
  if (!loaded || stroke || (event.button !== 0 && event.button !== 2)) return;
  const cell = pointerCell(event);
  if (!cell) return;
  event.preventDefault();
  map.focus({ preventScroll: true });
  showCursor(cell);
  const activeTool = event.button === 2 ? "erase" : event.altKey ? "pick" : tool;
  useTool(cell, activeTool, event.pointerId);
});
map.addEventListener("pointermove", (event) => {
  if (stroke && stroke.pointerId !== event.pointerId) return;
  const cell = pointerCell(event);
  showCursor(cell);
  if (!stroke) return;
  if (cell) paintLine(stroke.cell ?? cell, cell, stroke);
  stroke.cell = cell;
});
for (const eventName of ["pointerup", "pointercancel", "lostpointercapture"]) {
  map.addEventListener(eventName, (event) => {
    if (stroke?.pointerId === event.pointerId) finishStroke();
  });
}
map.addEventListener("pointerleave", () => showCursor(null));
map.addEventListener("blur", () => showCursor(null));
map.addEventListener("contextmenu", (event) => event.preventDefault());
map.addEventListener("keydown", (event) => {
  const cell = cursorCell ?? { x: 0, y: 0 };
  const arrows = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1] };
  if (arrows[event.key]) {
    event.preventDefault();
    const [dx, dy] = arrows[event.key];
    showCursor({
      x: Math.min(level.width - 1, Math.max(0, cell.x + dx)),
      y: Math.min(level.height - 1, Math.max(0, cell.y + dy)),
    });
    const viewport = $("viewport");
    const bounds = viewport.getBoundingClientRect();
    const cursor = $("cursor").getBoundingClientRect();
    if (cursor.left < bounds.left) viewport.scrollLeft -= bounds.left - cursor.left + 8;
    if (cursor.right > bounds.right) viewport.scrollLeft += cursor.right - bounds.right + 8;
    if (cursor.top < bounds.top) viewport.scrollTop -= bounds.top - cursor.top + 8;
    if (cursor.bottom > bounds.bottom) viewport.scrollTop += cursor.bottom - bounds.bottom + 8;
  } else if (event.key === " " && loaded && !stroke) {
    event.preventDefault();
    showCursor(cell);
    useTool(cell, tool);
  }
});

$("level-name").addEventListener("input", (event) => {
  level.title = event.target.value;
  clearTimeout(saveTimer);
  saveTimer = setTimeout(persist, 150);
});
window.addEventListener("pagehide", persist);
$("undo").addEventListener("click", () => travel(undoStack, redoStack, "Undone"));
$("redo").addEventListener("click", () => travel(redoStack, undoStack, "Redone"));
$("grid-toggle").addEventListener("click", toggleGrid);
$("zoom-out").addEventListener("click", () => changeZoom(-1));
$("zoom-in").addEventListener("click", () => changeZoom(1));
$("zoom-fit").addEventListener("click", fitMap);
$("resize-form").addEventListener("submit", (event) => {
  event.preventDefault();
  const fields = event.currentTarget.elements;
  resizeMap(Number(fields.width.value), Number(fields.height.value));
});
$("new-level").addEventListener("click", () => $("new-dialog").showModal());
$("cancel-new").addEventListener("click", () => $("new-dialog").close());
$("new-form").addEventListener("submit", (event) => {
  event.preventDefault();
  const fields = event.currentTarget.elements;
  replaceLevel(emptyLevel(fields.title.value.trim() || "Untitled level", Number(fields.width.value), Number(fields.height.value)), "New level created");
  $("new-dialog").close();
  fitMap();
});
$("import-level").addEventListener("click", () => $("level-file").click());
$("level-file").addEventListener("change", async (event) => {
  const file = event.target.files[0];
  event.target.value = "";
  if (!file) return;
  try {
    const data = validate(JSON.parse(await file.text()));
    replaceLevel(data, "Level opened");
    fitMap();
  } catch (error) {
    notice(error instanceof SyntaxError ? "This file is not valid JSON." : error.message);
  }
});
$("save-level").addEventListener("click", () => {
  downloadJSON(level, filename() + ".json");
  notice("Level JSON downloaded");
});
$("save-atlas").addEventListener("click", () => downloadJSON(atlas, "tiles.json"));
$("save-png").addEventListener("click", () => {
  if (!loaded) return;
  const output = document.createElement("canvas");
  output.width = map.width;
  output.height = map.height;
  drawMap(output.getContext("2d"), level.layerOrder.filter((name) => visible.get(name) !== false));
  const name = filename();
  output.toBlob((blob) => {
    if (!blob) return notice("Could not export the map PNG.");
    download(blob, name + ".png");
    notice("Map PNG downloaded");
  });
});
window.addEventListener("keydown", (event) => {
  if ($("new-dialog").open || event.target.matches("input, select, textarea, [contenteditable]")) return;
  const key = event.key.toLowerCase();
  if ((event.ctrlKey || event.metaKey) && (key === "z" || key === "y")) {
    event.preventDefault();
    if (key === "y" || event.shiftKey) travel(redoStack, undoStack, "Redone");
    else travel(undoStack, redoStack, "Undone");
  } else if (!event.ctrlKey && !event.metaKey && !event.altKey) {
    const shortcuts = { b: "paint", e: "erase", f: "fill", i: "pick", p: "plate", t: "item" };
    if (shortcuts[key]) setTool(shortcuts[key]);
    if (key === "g") toggleGrid();
    if (key === "r") rotateSelected();
  }
});

init();
sheet.decode().then(() => {
  loaded = true;
  renderPalette();
  renderMap();
}, () => {
  notice("The tile atlas could not be decoded.");
});
