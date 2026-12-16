"use strict";

// Tile gameplay properties, derived from atlas tile names plus explicit overrides.
// The editor stores no collision data, so this file is the single source of truth.
// Tune the override sets here as real levels land.

const SOLID_NAME_KEYWORDS = [
  "wall",        // all outer/inner wall pieces and wall junctions
  "hole",        // Objects/Hole
  "cage",        // Objects/Cage
  "bush",        // Bushes/*
  "scrub",       // Bushes/Low scrub
  "campfire",    // Fire/Campfire + flare
  "ground flame",// Fire/Ground flame
  "chess",       // Chess pieces act as obstacles
];

const HAZARD_NAME_KEYWORDS = [
  "lava",        // Effects/Dungeon lava tiles
  "spike",       // Hazards/Spikes: floor and wall-mounted spikes
];

const SOLID_EXPLICIT = new Set([
  // ids the name match misses (add future tuning here)
]);

const NON_SOLID_EXPLICIT = new Set([
  // ids the name match wrongly hits (e.g. a "wall hole" that should be walkable)
]);

const solidIds = new Set(SOLID_EXPLICIT);
const hazardIds = new Set();

for (const tile of atlas.tiles) {
  const name = tile.name.toLowerCase();
  if (tile.group === "Chess"
      || SOLID_NAME_KEYWORDS.some((keyword) => name.includes(keyword))) {
    solidIds.add(tile.id);
  }
  if (HAZARD_NAME_KEYWORDS.some((keyword) => name.includes(keyword))) hazardIds.add(tile.id);
  if (NON_SOLID_EXPLICIT.has(tile.id)) solidIds.delete(tile.id);
}

function isSolid(id) {
  return solidIds.has(id);
}

function isHazard(id) {
  return hazardIds.has(id);
}
