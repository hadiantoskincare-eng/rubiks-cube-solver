// Rubik's cube solver — fresh implementation of Kociemba's two-phase algorithm
// (Herbert Kociemba; coordinates / pruning tables as in the published algorithm),
// plus an optimizing search (keeps the best solution within a node budget),
// a solution-reduction pass, inverse-cube attempts, and budgeted deepening.
// Plain JavaScript in a .ts file (erasable syntax only). Deterministic: every
// limit is a node/expansion count; the wall clock and environment are never read.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// Corner slots: URF UFL ULB UBR DFR DLF DBL DRB (0..7)
// Edge slots:   UR UF UL UB DR DF DL DB FR FL BL BR (0..11)
// A basic move lists, for each destination slot, the source slot and the
// orientation added there. Standard Kociemba cubie definitions.
const CPM = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7], [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const COM = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const EPM = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const EOM = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Facelet indices of each corner / edge slot, in Kociemba facelet order
// (faces U R F D L B, 9 facelets each, row by row).
const fl = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FL = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FL = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

class Cube {
  constructor() {
    this.cp = [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone() {
    const c = new Cube();
    c.cp = this.cp.slice(); c.co = this.co.slice();
    c.ep = this.ep.slice(); c.eo = this.eo.slice();
    return c;
  }
  // Apply one quarter turn of face f (0..5).
  turnFace(f) {
    const pm = CPM[f], om = COM[f], qm = EPM[f], rm = EOM[f];
    const cp = this.cp, co = this.co, ep = this.ep, eo = this.eo;
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { ncp[i] = cp[pm[i]]; nco[i] = (co[pm[i]] + om[i]) % 3; }
    for (let i = 0; i < 12; i++) { nep[i] = ep[qm[i]]; neo[i] = (eo[qm[i]] + rm[i]) % 2; }
    this.cp = ncp; this.co = nco; this.ep = nep; this.eo = neo;
    return this;
  }
  // Apply move m (face*3 + power: 0 quarter, 1 half, 2 counter-quarter).
  turn(m) {
    const f = (m / 3) | 0, p = m % 3;
    for (let k = 0; k <= p; k++) this.turnFace(f);
    return this;
  }
  apply(moves) { for (const m of moves) this.turn(m); return this; }
  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++)
      for (let n = 0; n < 3; n++) out[CORNER_FL[i][(n + this.co[i]) % 3]] = CORNER_COL[this.cp[i]][n];
    for (let i = 0; i < 12; i++)
      for (let n = 0; n < 2; n++) out[EDGE_FL[i][(n + this.eo[i]) % 2]] = EDGE_COL[this.ep[i]][n];
    return out.join('');
  }
  // The inverse cube: solving it and inverting the moves solves this cube.
  inverse() {
    const c = new Cube();
    for (let i = 0; i < 8; i++) { c.cp[this.cp[i]] = i; c.co[this.cp[i]] = (3 - this.co[i]) % 3; }
    for (let i = 0; i < 12; i++) { c.ep[this.ep[i]] = i; c.eo[this.ep[i]] = this.eo[i]; }
    return c;
  }
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FL[i][ori]] !== 'U' && s[CORNER_FL[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FL[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FL[i][(ori + 2) % 3]];
      const j = CORNER_COL.findIndex((cc) => cc[0] === s[CORNER_FL[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j; c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FL[i][0]], b = s[EDGE_FL[i][1]];
      let j = EDGE_COL.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) { j = EDGE_COL.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j);
      c.ep[i] = j; c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

// ---------------------------------------------------------------- coordinates
// Kociemba coordinates. twist: base-3 orientation of corners 0..6 (2187).
// flip: base-2 orientation of edges 0..10 (2048). Permutation indices use the
// combinatorial number system (combination rank + Lehmer code) for a chosen
// subset of pieces, in the two scan directions the algorithm needs.

const Cnk = (n, k) => {
  if (n < k || k < 0) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const fact = (n) => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const rotL = (a, l, r) => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotR = (a, l, r) => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

// Permutation index for pieces `start..end` (corners if corners=true, else
// edges). fromEnd=true scans the position set from the far end (used for the
// slice edges FR..BR, whose combination rank is then 0 when they sit in the
// slice). Returns {get(cube), set(cube, index)}.
function permIndex(corners, start, end, fromEnd = false) {
  const n = end - start;               // pieces tracked - 1
  const maxB = fact(n + 1);
  const maxPos = corners ? 7 : 11;
  const key = corners ? 'cp' : 'ep';
  const sel = new Array(n + 1).fill(0);
  return {
    set(cube, index) {
      for (let i = 0; i <= n; i++) sel[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = cube[key];
      for (let i = 0; i <= maxPos; i++) perm[i] = -1;
      for (let j = 1; j <= n; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) { rotR(sel, 0, j); k--; }
      }
      let x = n;
      if (fromEnd) {
        for (let j = 0; j <= maxPos; j++) {
          const c = Cnk(maxPos - j, x + 1);
          if (a - c >= 0) { perm[j] = sel[n - x]; a -= c; x--; }
        }
      } else {
        for (let j = maxPos; j >= 0; j--) {
          const c = Cnk(j, x + 1);
          if (a - c >= 0) { perm[j] = sel[x]; a -= c; x--; }
        }
      }
      return cube;
    },
    get(cube) {
      const perm = cube[key];
      for (let i = 0; i <= n; i++) sel[i] = -1;
      let a = 0, b = 0, x = 0;
      if (fromEnd) {
        for (let j = maxPos; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) {
            a += Cnk(maxPos - j, x + 1);
            sel[n - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= maxPos; j++) {
          if (start <= perm[j] && perm[j] <= end) {
            a += Cnk(j, x + 1);
            sel[x] = perm[j];
            x++;
          }
        }
      }
      for (let j = n; j >= 0; j--) {
        let k = 0;
        while (sel[j] !== start + j) { rotL(sel, 0, j); k++; }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}

const COORD = {
  twist: {
    set(cube, v) {
      let p = 0;
      for (let i = 6; i >= 0; i--) { cube.co[i] = v % 3; v = (v / 3) | 0; p += cube.co[i]; }
      cube.co[7] = (3 - (p % 3)) % 3;
      return cube;
    },
    get(cube) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i]; return v; },
  },
  flip: {
    set(cube, v) {
      let p = 0;
      for (let i = 10; i >= 0; i--) { cube.eo[i] = v % 2; v = (v / 2) | 0; p += cube.eo[i]; }
      cube.eo[11] = (2 - (p % 2)) % 2;
      return cube;
    },
    get(cube) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i]; return v; },
  },
  URFtoDLF: permIndex(true, 0, 5),
  URtoUL: permIndex(false, 0, 2),
  UBtoDF: permIndex(false, 3, 5),
  URtoDF: permIndex(false, 0, 5),
  FRtoBR: permIndex(false, 8, 11, true),
};

const cornerParity = (cube) => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

// ---------------------------------------------------------------- tables
const N_TWIST = 2187, N_FLIP = 2048, N_FRtoBR = 11880, N_SLICE1 = 495, N_SLICE2 = 24;
const N_URFtoDLF = 20160, N_URtoDF = 20160, N_URtoUL = 1320, N_UBtoDF = 1320, N_PARITY = 2;
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// Next faces after face `last` (6 = start): never the same face twice, and an
// opposite face only in the order U D, R L, F B (commuting pairs, one order).
const NEXT1 = Array.from({ length: 7 }, (_, last) => {
  const out = [];
  for (let f = 0; f < 6; f++)
    if (last === 6 || (f !== last && f !== last - 3))
      for (let p = 0; p < 3; p++) out.push(f * 3 + p);
  return Int8Array.from(out);
});
const NEXT2 = Array.from({ length: 7 }, (_, last) =>
  Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));

const T = {};

function moveTable(corners, coord, size) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        cube.turnFace(j);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      cube.turnFace(j); // fourth turn restores the cube
    }
  }
  return table;
}

function pruningTable(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) { table[j] = depth + 1; done++; }
      }
    }
  }
  return table;
}

function initTables() {
  if (T.ready) return;
  T.twist = moveTable(true, 'twist', N_TWIST);
  T.flip = moveTable(false, 'flip', N_FLIP);
  T.FRtoBR = moveTable(false, 'FRtoBR', N_FRtoBR);
  T.URFtoDLF = moveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = moveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = moveTable(false, 'URtoUL', N_URtoUL);
  T.UBtoDF = moveTable(false, 'UBtoDF', N_UBtoDF);
  T.merge = new Int32Array(336 * 336);
  const a = new Cube(), b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let bad = false;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { bad = true; break; }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = bad ? -1 : COORD.URtoDF.get(b);
    }
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  T.sliceTwist = pruningTable(N_SLICE1 * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE1, twist = (i / N_SLICE1) | 0;
    return T.twist[twist * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = pruningTable(N_SLICE1 * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE1, flip = (i / N_SLICE1) | 0;
    return T.flip[flip * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceURFtoDLFParity = pruningTable(N_SLICE2 * N_URFtoDLF * N_PARITY, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % N_SLICE2, c = (i / 2 / N_SLICE2) | 0;
    return (T.URFtoDLF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = pruningTable(N_SLICE2 * N_URtoDF * N_PARITY, MOVES2, (i, m) => {
    const parity = i % 2, slice = ((i / 2) | 0) % N_SLICE2, c = (i / 2 / N_SLICE2) | 0;
    return (T.URtoDF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.ready = true;
}

// ---------------------------------------------------------------- two-phase search
// Optimizing Kociemba search: iterates phase-1 depths, runs phase 2 for each
// phase-1 solution found, keeps the shortest total within a fixed node budget.
// {moves, nodes}; moves is null when nothing fits maxLength.
function solve(cube, { maxLength = 22, nodes = Infinity } = {}) {
  initTables();
  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube);
  const urtoul0 = COORD.URtoUL.get(cube);
  const ubtodf0 = COORD.UBtoDF.get(cube);

  const path = new Int8Array(64);
  let best = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;

  const dist1 = (flip, twist, slice) =>
    Math.max(T.sliceFlip[N_SLICE1 * flip + slice], T.sliceTwist[N_SLICE1 * twist + slice]);
  const dist2 = (urtodf, urftodlf, frtobr, parity) =>
    Math.max(
      T.sliceURtoDFParity[(N_SLICE2 * urtodf + frtobr) * 2 + parity],
      T.sliceURFtoDLFParity[(N_SLICE2 * urftodlf + frtobr) * 2 + parity],
    );

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last) {
    if (++spent > nodes) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, T.URtoDF[urtodf * 18 + m], T.URFtoDLF[urftodlf * 18 + m],
        T.FRtoBR[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0, frtobr = frtobr0, parity = parity0;
    let urtoul = urtoul0, ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m];
      frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = T.URtoUL[urtoul * 18 + m];
      ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, last) {
    if (++spent > nodes) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m],
        (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return { moves: best, nodes: spent };
}

// ---------------------------------------------------------------- reduction
// Merge/cancel adjacent same-face moves; opposite-face neighbours commute, so
// swap one past the other when that creates a mergeable pair. Repeat to fixpoint.
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of each face
function reduceMoves(moves) {
  const a = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < a.length; i++) {
      const f1 = (a[i] / 3) | 0, f2 = (a[i + 1] / 3) | 0;
      if (f1 === f2) {
        const p = (a[i] % 3) + (a[i + 1] % 3) + 2; // quarter-turns: 0->1, 1->2, 2->3
        if (p % 4 === 0) a.splice(i, 2);
        else a.splice(i, 2, f1 * 3 + ((p % 4) - 1));
        changed = true;
        break;
      }
      if (OPP[f1] === f2 && i + 2 < a.length && ((a[i + 2] / 3) | 0) === f1) {
        // a[i] and a[i+1] commute; swap so a[i+1],a[i+2] become adjacent same-face
        const t = a[i]; a[i] = a[i + 1]; a[i + 1] = t;
        changed = true;
        break;
      }
    }
  }
  return a;
}

// Invert a move list: reverse order, invert each move (quarter <-> counter).
function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = (m / 3 | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3));
  }
  return out;
}

// ---------------------------------------------------------------- rotations
// Whole-cube rotations, built from 3D facelet coordinates. A rotation gives a
// different phase-1 axis (UD / FB / RL), hence a genuinely different two-phase
// search; solving the rotated cube and mapping the moves back (each move's
// face through the inverse face permutation, same power) solves the original.
// Facelet (face f, row r, col c) as seen from outside: position + normal;
// axes x right, y up, z out of F.
function faceletCoord(f, r, c) {
  switch (f) {
    case 0: return { p: [c - 1, 1, r - 1], n: [0, 1, 0] };   // U
    case 1: return { p: [1, 1 - r, 1 - c], n: [1, 0, 0] };   // R
    case 2: return { p: [c - 1, 1 - r, 1], n: [0, 0, 1] };   // F
    case 3: return { p: [c - 1, -1, 1 - r], n: [0, -1, 0] }; // D
    case 4: return { p: [-1, 1 - r, c - 1], n: [-1, 0, 0] }; // L
    case 5: return { p: [1 - c, 1 - r, -1], n: [0, 0, -1] }; // B
  }
}
const FL_KEY = new Map();
for (let i = 0; i < 54; i++) {
  const { p, n } = faceletCoord((i / 9) | 0, ((i % 9) / 3) | 0, i % 3);
  FL_KEY.set(p.join(',') + '|' + n.join(','), i);
}
const matApply = (M, v) => [
  M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2],
  M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2],
  M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2],
];
// The three phase-1 axes: identity (UD), U->F (FB), U->R (RL).
const ROT_MATS = [
  [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
  [[1, 0, 0], [0, 0, -1], [0, 1, 0]],
  [[0, 1, 0], [-1, 0, 0], [0, 0, 1]],
];
function buildRot(M) {
  const P = new Array(54);
  for (let i = 0; i < 54; i++) {
    const { p, n } = faceletCoord((i / 9) | 0, ((i % 9) / 3) | 0, i % 3);
    const p2 = matApply(M, p), n2 = matApply(M, n);
    P[i] = FL_KEY.get(p2.join(',') + '|' + n2.join(','));
  }
  const phi = new Array(6);
  for (let f = 0; f < 6; f++) phi[f] = ((P[9 * f + 4] - 4) / 9) | 0;
  const phiInv = new Array(6);
  for (let f = 0; f < 6; f++) phiInv[phi[f]] = f;
  return { P, phiInv };
}
// Facelet parser with the colour->face map taken from the centres, so it
// parses rotated cubes (whose centres do not match their faces).
function parseGeneral(s) {
  const colFace = {};
  for (let f = 0; f < 6; f++) colFace[s[9 * f + 4]] = FACES[f];
  const c = new Cube();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && colFace[s[CORNER_FL[i][ori]]] !== 'U' && colFace[s[CORNER_FL[i][ori]]] !== 'D') ori++;
    if (ori === 3) return null;
    const key = [0, 1, 2].map((n) => colFace[s[CORNER_FL[i][(ori + n) % 3]]]).join('');
    const j = CORNER_COL.indexOf(key);
    if (j < 0) return null;
    c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = colFace[s[EDGE_FL[i][0]]], b = colFace[s[EDGE_FL[i][1]]];
    let j = EDGE_COL.indexOf(a + b);
    let o = 0;
    if (j < 0) { j = EDGE_COL.indexOf(b + a); o = 1; }
    if (j < 0) return null;
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
function rotateCube(cube, rot) {
  const s = cube.toFacelets();
  const t = new Array(54);
  for (let i = 0; i < 54; i++) t[rot.P[i]] = s[i];
  return parseGeneral(t.join(''));
}
function mapMovesBack(moves, phiInv) {
  return moves.map((m) => phiInv[(m / 3) | 0] * 3 + (m % 3));
}

// ---------------------------------------------------------------- driver
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FLOOR_NODES = 2000000;   // per-cube budget for the banked floor (covers phase-1 depth 11)
const FLOOR_RETRY_NODES = 15000000; // when the floor finds nothing (phase-1 depth 12)
const ROT_NODES = 10000000;    // per rotation attempt in the axis sweep
const IMPROVE_NODES = 5000000; // per attempt in the improvement pass

function writeSol(id, moves) {
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}

function main() {
  initTables();
  const ids = readdirSync(IN_DIR).sort();
  const cubes = [];
  for (const id of ids) {
    const cube = Cube.fromFacelets(readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim());
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    cubes.push({ id, cube, best: null });
  }
  // Layer 1 — bank a floor for every cube first.
  for (const c of cubes) {
    const r = solve(c.cube, { maxLength: 22, nodes: FLOOR_NODES });
    let moves = r.moves ? reduceMoves(r.moves) : null;
    if (!moves) { // floor must never fail; retry with a bigger budget if it did
      const r2 = solve(c.cube, { maxLength: 22, nodes: FLOOR_RETRY_NODES });
      moves = r2.moves ? reduceMoves(r2.moves) : [];
    }
    c.best = moves;
    writeSol(c.id, moves);
  }
  // Axis sweep — the FB and RL phase-1 axes give genuinely different
  // two-phase searches; a shorter solution found there maps back.
  const rots = ROT_MATS.slice(1).map(buildRot);
  for (const c of cubes) {
    if (c.best.length <= 14) continue;
    for (const rot of rots) {
      const target = c.best.length - 1;
      if (target < 14) break;
      const rc = rotateCube(c.cube, rot);
      if (rc === null) continue;
      const r = solve(rc, { maxLength: target, nodes: ROT_NODES });
      if (r.moves) {
        const m = reduceMoves(mapMovesBack(reduceMoves(r.moves), rot.phiInv));
        if (m.length < c.best.length) { c.best = m; writeSol(c.id, m); }
      }
    }
  }
  // Improvement — deepest need first (longest incumbent first; par is 14..16
  // so length is a good proxy for distance above par). Each cube gets a
  // direct attempt and an inverse-cube attempt at one move under its best.
  const order = cubes.slice().sort((a, b) => b.best.length - a.best.length);
  for (const c of order) {
    if (c.best.length <= 14) continue;
    const target = c.best.length - 1;
    const r = solve(c.cube, { maxLength: target, nodes: IMPROVE_NODES });
    if (r.moves) {
      const m = reduceMoves(r.moves);
      if (m.length < c.best.length) { c.best = m; writeSol(c.id, m); }
    }
    if (c.best.length <= 14) continue;
    const inv = c.cube.inverse();
    const r2 = solve(inv, { maxLength: target, nodes: IMPROVE_NODES });
    if (r2.moves) {
      const m = reduceMoves(invertMoves(r2.moves));
      if (m.length < c.best.length) { c.best = m; writeSol(c.id, m); }
    }
  }
}

main();
