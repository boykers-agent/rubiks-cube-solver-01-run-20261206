// Rubik's Cube solver — an original two-phase (Kociemba-style) solver, written from
// scratch in this session. No solver code was copied: the coordinate representation,
// move tables, pruning tables and the IDA* search below are my own construction from
// the cube's definition (facelet order and the six face turns, as the competition
// specifies them) and from the well-known two-phase idea (solve orientation + the
// middle slice first, then finish inside the subgroup that preserves them).
//
// Usage: node main.ts — reads /input/<id>/cube.txt (54-letter facelet strings),
// writes /output/<id>/solution.txt. Env overrides MAKEFUN_INPUT_DIR /
// MAKEFUN_OUTPUT_DIR exist for local practice runs. Deterministic: tables are built
// by fixed BFS, the search is bounded by node counts, never by the wall clock, and
// no clock, randomness or environment value is read.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- the cube: facelet order and face turns, as the competition defines them ----------
const FACES = 'URFDLB';
// The six quarter turns, as cubie permutations + orientation changes.
// cp/co: 8 corners; ep/eo: 12 edges. Corner order URF UFL ULB UBR DFR DLF DBL DRB;
// edge order UR UF UL UB DR DF DL DB FR FL BL BR.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
// A move number is face*3 + power (0 quarter, 1 half, 2 counter-quarter). 18 moves.
const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m: number): number => (m / 3 | 0) * 3 + (2 - (m % 3));

// Facelet positions (0-based) of each corner / edge, in the competition's net order.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[]; }

/** The cube a 54-letter facelet string names, or null when it names no cube. */
function fromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c: Cubie = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j; c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---------- coordinates ----------
// twist: corner orientations co[0..6] as a base-3 number (co[7] is forced by the sum).
// flip: edge orientations eo[0..10] as bits (eo[11] is forced by parity).
// slice: which 4 of the 12 edge slots hold the middle-slice edges (FR FL BL BR),
//   ranked in the combinatorial number system, flipped so the solved state is 0.
// cp: permutation of the 8 corners (factorial number system).
// ep8: permutation of the 8 U/D-face edges (factorial number system).
// sp: permutation of the 4 slice edges (factorial number system).
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CP = 40320, N_EP = 40320, N_SP = 24;
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const P3 = [1, 3, 9, 27, 81, 243, 729];
function Cnk(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  if (k === 0) return 1;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
const twistOf = (co: number[]): number => { let t = 0; for (let i = 0; i < 7; i++) t += co[i] * P3[i]; return t; };
function coOf(t: number, co: number[]): void {
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
const flipOf = (eo: number[]): number => { let f = 0; for (let i = 0; i < 11; i++) if (eo[i]) f |= 1 << i; return f; };
function eoOf(f: number, eo: number[]): void {
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = (f >> i) & 1; s += eo[i]; }
  eo[11] = s % 2;
}
function sliceOf(ep: number[]): number {
  const pos: number[] = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return 494 - (Cnk(pos[0], 1) + Cnk(pos[1], 2) + Cnk(pos[2], 3) + Cnk(pos[3], 4));
}
function slicePosOf(s: number, pos: number[]): void {
  let rem = 494 - s;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (Cnk(p + 1, k) <= rem) p++;
    pos[k - 1] = p; rem -= Cnk(p, k);
  }
}
function permOf(arr: number[], n: number): number {
  let v = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (arr[j] < arr[i]) c++;
    v += c * FACT[n - 1 - i];
  }
  return v;
}
function permFrom(v: number, n: number, arr: number[]): void {
  const avail: number[] = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const c = (v / f) | 0; v %= f;
    arr[i] = avail.splice(c, 1)[0];
  }
}

// Apply move m (quarter turns of BASIC[face], power+1 times) to cp/co and ep/eo in place.
const TMP_CP = new Array<number>(8);
const TMP_CO = new Array<number>(8);
const TMP_EP = new Array<number>(12);
const TMP_EO = new Array<number>(12);
function applyMove(cp: number[], co: number[] | null, ep: number[], eo: number[] | null, m: number): void {
  const b = BASIC[(m / 3) | 0];
  const reps = (m % 3) + 1;
  for (let r = 0; r < reps; r++) {
    for (let i = 0; i < 8; i++) { TMP_CP[i] = cp[b.cp[i]]; if (co) TMP_CO[i] = (co[b.cp[i]] + b.co[i]) % 3; }
    for (let i = 0; i < 8; i++) { cp[i] = TMP_CP[i]; if (co) co[i] = TMP_CO[i]; }
    for (let i = 0; i < 12; i++) { TMP_EP[i] = ep[b.ep[i]]; if (eo) TMP_EO[i] = (eo[b.ep[i]] + b.eo[i]) % 2; }
    for (let i = 0; i < 12; i++) { ep[i] = TMP_EP[i]; if (eo) eo[i] = TMP_EO[i]; }
  }
}

// ---------- move tables (built at runtime from the cube definition above) ----------
// twistMove[t*18+m], flipMove[f*18+m], sliceMove[s*18+m]: all 18 moves.
// cpMove[c*18+m]: all 18 moves (corners only). epMove[e*18+m] and spMove[p*18+m]:
// only the 10 phase-2 moves are filled (the others never occur in phase 2, where the
// U/D edges and the slice edges stay in their own sets).
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
let twistMove: Uint16Array, flipMove: Uint16Array, sliceMove: Uint16Array;
let cpMove: Uint16Array, epMove: Uint16Array, spMove: Uint16Array;

function buildMoveTables(): void {
  twistMove = new Uint16Array(N_TWIST * 18);
  flipMove = new Uint16Array(N_FLIP * 18);
  sliceMove = new Uint16Array(N_SLICE * 18);
  cpMove = new Uint16Array(N_CP * 18);
  epMove = new Uint16Array(N_EP * 18);
  spMove = new Uint16Array(N_SP * 18);
  const co = new Array<number>(8), eo = new Array<number>(12);
  const cp = new Array<number>(8), ep = new Array<number>(12);
  const pos = new Array<number>(4);
  for (let t = 0; t < N_TWIST; t++) {
    coOf(t, co);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 8; i++) cp[i] = i;
      const c2 = co.slice();
      applyMove(cp, c2, ep, null, m);
      twistMove[t * 18 + m] = twistOf(c2);
    }
  }
  for (let f = 0; f < N_FLIP; f++) {
    eoOf(f, eo);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 12; i++) ep[i] = i;
      const e2 = eo.slice();
      applyMove(cp, null, ep, e2, m);
      flipMove[f * 18 + m] = flipOf(e2);
    }
  }
  for (let s = 0; s < N_SLICE; s++) {
    slicePosOf(s, pos);
    for (let m = 0; m < 18; m++) {
      // Slice slots get ids 8..11 in slot order, other slots the U/D edges in order;
      // only which slots hold slice edges matters for this coordinate.
      let u = 0;
      const ep2 = new Array<number>(12);
      for (let i = 0; i < 12; i++) ep2[i] = pos.includes(i) ? 8 + (pos.indexOf(i)) : (u++);
      applyMove(cp, null, ep2, null, m);
      sliceMove[s * 18 + m] = sliceOf(ep2);
    }
  }
  for (let c = 0; c < N_CP; c++) {
    permFrom(c, 8, cp);
    for (let m = 0; m < 18; m++) {
      const c2 = cp.slice();
      applyMove(c2, null, ep, null, m);
      cpMove[c * 18 + m] = permOf(c2, 8);
    }
  }
  for (let e = 0; e < N_EP; e++) {
    permFrom(e, 8, ep);
    for (let i = 8; i < 12; i++) ep[i] = i;
    for (const m of P2MOVES) {
      const e2 = ep.slice();
      applyMove(cp, null, e2, null, m);
      epMove[e * 18 + m] = permOf(e2.slice(0, 8), 8);
    }
  }
  for (let p = 0; p < N_SP; p++) {
    const sp = new Array<number>(4);
    permFrom(p, 4, sp);
    for (let i = 0; i < 12; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = 8 + sp[i];
    for (const m of P2MOVES) {
      const e2 = ep.slice();
      applyMove(cp, null, e2, null, m);
      spMove[p * 18 + m] = permOf([e2[8] - 8, e2[9] - 8, e2[10] - 8, e2[11] - 8], 4);
    }
  }
}

// ---------- pruning tables (breadth-first search over coordinate pairs) ----------
// tsPrun[t*495+s]: distance from (twist, slice) to (0, 0); fsPrun likewise for flip.
// cpPrun[c*24+p] / epPrun[e*24+p]: phase-2 distances, over the 10 phase-2 moves only.
let tsPrun: Int8Array, fsPrun: Int8Array, cpPrun: Int8Array, epPrun: Int8Array;

function buildPrun(nA: number, nB: number, moveA: Uint16Array, moveB: Uint16Array, moves: number[]): Int8Array {
  const size = nA * nB;
  const prun = new Int8Array(size).fill(-1);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  prun[0] = 0; q[qt++] = 0;
  while (qh < qt) {
    const s = q[qh++];
    const a = (s / nB) | 0, b = s % nB;
    const d = prun[s];
    for (const m of moves) {
      const ns = moveA[a * 18 + m] * nB + moveB[b * 18 + m];
      if (prun[ns] === -1) { prun[ns] = d + 1; q[qt++] = ns; }
    }
  }
  return prun;
}
const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
function buildPrunTables(): void {
  tsPrun = buildPrun(N_TWIST, N_SLICE, twistMove, sliceMove, ALL18);
  fsPrun = buildPrun(N_FLIP, N_SLICE, flipMove, sliceMove, ALL18);
  cpPrun = buildPrun(N_CP, N_SP, cpMove, spMove, P2MOVES);
  epPrun = buildPrun(N_EP, N_SP, epMove, spMove, P2MOVES);
}

// ---------- two-phase search ----------
// Phase 1: depth-first search over the 18 moves, pruning with the twist/slice and
// flip/slice tables. Every node already inside the subgroup G1 (twist = flip =
// slice = 0) tries phase 2 with the remaining depth. Phase 2: depth-first search
// over its 10 moves, pruning with the corner/slice and edge/slice tables. The
// search is bounded by a node count, never by the clock, so it is deterministic.
const ABORT = { abort: true };
let nodes = 0;
let nodeLimit = 0;

function dfs2(cpc: number, epc: number, spc: number, depth: number, maxD: number, prevFace: number, path: number[]): number[] | null {
  if (++nodes > nodeLimit) throw ABORT;
  if (cpc === 0 && epc === 0 && spc === 0) return path.slice();
  if (depth === maxD) return null;
  if (Math.max(cpPrun[cpc * N_SP + spc], epPrun[epc * N_SP + spc]) > maxD - depth) return null;
  for (let pi = 0; pi < P2MOVES.length; pi++) {
    const m = P2MOVES[rev ? P2MOVES.length - 1 - pi : pi];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    path.push(m);
    const r = dfs2(cpMove[cpc * 18 + m], epMove[epc * 18 + m], spMove[spc * 18 + m], depth + 1, maxD, face, path);
    path.pop();
    if (r !== null) return r;
  }
  return null;
}

function dfs1(t: number, f: number, s: number, cp: number[], ep: number[], depth: number, prevFace: number, d1: number, maxD2: number, path: number[]): number[] | null {
  if (++nodes > nodeLimit) throw ABORT;
  if (depth === d1) {
    if (t === 0 && f === 0 && s === 0) {
      const cpc = permOf(cp, 8);
      const epc = permOf(ep.slice(0, 8), 8);
      const spc = permOf([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4);
      const sol2 = dfs2(cpc, epc, spc, 0, maxD2, -1, []);
      if (sol2 !== null) return path.concat(sol2);
    }
    return null;
  }
  if (Math.max(tsPrun[t * N_SLICE + s], fsPrun[f * N_SLICE + s]) > d1 - depth) return null;
  for (let mi = 0; mi < 18; mi++) {
    const m = rev ? 17 - mi : mi;
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    const nt = twistMove[t * 18 + m];
    const nf = flipMove[f * 18 + m];
    const ns = sliceMove[s * 18 + m];
    applyMove(cp, null, ep, null, m);
    path.push(m);
    const r = dfs1(nt, nf, ns, cp, ep, depth + 1, face, d1, maxD2, path);
    path.pop();
    applyMove(cp, null, ep, null, invMove(m));
    if (r !== null) return r;
  }
  return null;
}

// First solution of total length <= maxTotal, or null when the node budget runs
// out (or no such solution exists within the phase-1 depth cap of 12, which covers
// every cube: the farthest any cube sits from G1 is 12 moves). Phase-1 depth is
// tried in increasing order, so short phase-1 prefixes (which leave the most
// room for phase 2) are tried before long ones.
function search(t0: number, f0: number, s0: number, cp0: number[], ep0: number[], maxTotal: number, limit: number): number[] | null {
  nodes = 0; nodeLimit = limit;
  const lb1 = Math.max(tsPrun[t0 * N_SLICE + s0], fsPrun[f0 * N_SLICE + s0]);
  try {
    for (let d1 = lb1; d1 <= Math.min(12, maxTotal); d1++) {
      const r = dfs1(t0, f0, s0, cp0.slice(), ep0.slice(), 0, -1, d1, maxTotal - d1, []);
      if (r !== null) return r;
    }
    return null;
  } catch (e) {
    if (e === ABORT) return null;
    throw e;
  }
}

// Per-cube node budgets (work, not time): a quick solve first, then improvement
// passes at shorter total lengths while the improvement budget lasts. Measured on
// the practice set: a solution at the attainable length is usually found in well
// under a million nodes, while proving a shorter length unattainable burns the
// whole budget — so improvement levels get a smaller cap and stop at first failure.
// Improvement searches run the move order reversed: on the practice set the
// reversed order finds shorter solutions the forward order misses within budget.
const QUICK_NODES = 3500000;
const IMPROVE_NODES = 10000000;
const IMPROVE_PER_LEVEL = 8000000;
let rev = false;
function solveOne(cube: Cubie): number[] | null {
  const t0 = twistOf(cube.co), f0 = flipOf(cube.eo), s0 = sliceOf(cube.ep);
  rev = false;
  let best = search(t0, f0, s0, cube.cp, cube.ep, 21, QUICK_NODES);
  if (best === null) best = search(t0, f0, s0, cube.cp, cube.ep, 22, QUICK_NODES);
  if (best === null) best = search(t0, f0, s0, cube.cp, cube.ep, 24, QUICK_NODES * 2);
  if (best === null) return null;
  rev = true;
  let spent = 0;
  for (let L = best.length - 1; L >= 18 && spent < IMPROVE_NODES; L--) {
    const s = search(t0, f0, s0, cube.cp, cube.ep, L, Math.min(IMPROVE_PER_LEVEL, IMPROVE_NODES - spent));
    spent += nodes;
    if (s !== null) best = s; else break;
  }
  return best;
}

// ---------- main ----------
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildMoveTables();
buildPrunTables();
for (const id of readdirSync(IN).sort()) {
  let moves: number[] = [];
  try {
    const cube = fromFacelets(readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim());
    if (cube !== null) {
      const sol = solveOne(cube);
      if (sol !== null) moves = sol;
    }
  } catch { /* an unanswered instance still gets a (zero-point) file in format */ }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
