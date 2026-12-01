// Readable optimal solver (dev copy). IDA* over the whole cube, heuristic = max over the 3 axes of a phase-1
// (orientation + slice) coset distance bound: exact "<= 8" bitmap from a forward BFS, else >= 9, plus two small
// exact tables (twist x slice, flip x slice). Coordinates are labelled by BFS over sticker states, so no decoder.
export const stats = { nodes: 0 };
const FACES = 'URFDLB';

// ---- geometry: facelet i -> position (x right, y up, z front) and outward normal
const G = [];
for (let i = 0; i < 54; i++) {
  const f = (i / 9) | 0, r = ((i % 9) / 3) | 0, c = i % 3;
  G.push([
    [c - 1, 1, r - 1, 0, 1, 0],
    [1, 1 - r, 1 - c, 1, 0, 0],
    [c - 1, 1 - r, 1, 0, 0, 1],
    [c - 1, -1, 1 - r, 0, -1, 0],
    [-1, 1 - r, c - 1, -1, 0, 0],
    [1 - c, 1 - r, -1, 0, 0, -1],
  ][f]);
}
const KEY = new Map(G.map((g, i) => [g.join(), i]));
const idxOf = (g) => KEY.get(g.join());
const rotT = (g) => [g[2], g[0], g[1], g[5], g[3], g[4]]; // 120 deg about (1,1,1): R->U, U->F, F->R
const normalFace = (nx, ny, nz) => G.findIndex((g, i) => i % 9 === 4 && g[3] === nx && g[4] === ny && g[5] === nz) / 9 | 0;

// quarter-turn source permutations: new[k] = old[Q[f][k]]
const P = [];
for (let f = 0; f < 6; f++) {
  const [, , , nx, ny, nz] = G[9 * f + 4];
  const q = [...Array(54).keys()];
  for (let i = 0; i < 54; i++) {
    const [x, y, z, a, b, c] = G[i];
    if (x * nx + y * ny + z * nz !== 1) continue;
    // v' = n(n.v) - n x v, applied to position and normal
    const rot = (vx, vy, vz) => {
      const d = vx * nx + vy * ny + vz * nz;
      return [nx * d - (ny * vz - nz * vy), ny * d - (nz * vx - nx * vz), nz * d - (nx * vy - ny * vx)];
    };
    q[idxOf([...rot(x, y, z), ...rot(a, b, c)])] = i;
  }
  const q2 = q.map((s) => q[s]), q3 = q2.map((s) => q[s]);
  P.push(q, q2, q3);
}
// whole-cube rotation T as facelet destination map + colour map
const TD = G.map((g) => idxOf(rotT(g)));
const TC = [0, 1, 2, 3, 4, 5].map((f) => { const g = rotT(G[9 * f + 4]); return normalFace(g[3], g[4], g[5]); });

export const parse = (s) => Uint8Array.from(s.trim(), (ch) => FACES.indexOf(ch));
export const str = (st) => [...st].map((c) => FACES[c]).join('');
export function apply(st, m) { const p = P[m], o = new Uint8Array(54); for (let k = 0; k < 54; k++) o[k] = st[p[k]]; return o; }
export function view(st, a) {
  for (let t = 0; t < a; t++) { const o = new Uint8Array(54); for (let i = 0; i < 54; i++) o[TD[i]] = TC[st[i]]; st = o; }
  return st;
}
export function mapMove(a, m) { let f = (m / 3) | 0; for (let t = 0; t < a; t++) f = TC[f]; return f * 3 + (m % 3); }

// ---- slots
const pos = (i) => G[i].slice(0, 3).join();
const corners = [], edges = [];
{
  const by = new Map();
  for (let i = 0; i < 54; i++) if (i % 9 !== 4) { const k = pos(i); by.has(k) || by.set(k, []); by.get(k).push(i); }
  for (const l of by.values()) {
    if (l.length === 3) corners.push(l);
    else {
      const ref = l.find((i) => (G[i][1] !== 0 ? G[i][4] !== 0 : G[i][5] !== 0));
      edges.push([ref, l.find((i) => i !== ref)]);
    }
  }
}
const twKey = (st) => { let k = 0; for (const l of corners) k = k * 3 + l.findIndex((i) => st[i] % 3 === 0); return k; };
const isE = (st, e) => st[e[0]] % 3 !== 0 && st[e[1]] % 3 !== 0;
const flKey = (st) => { let k = 0; for (const e of edges) { const c = st[e[0]] % 3; k = k * 2 + (c === 0 || (c === 2 && isE(st, e)) ? 0 : 1); } return k; };
const slKey = (st) => { let k = 0; for (const e of edges) k = k * 2 + (isE(st, e) ? 1 : 0); return k; };

function coord(keyFn, space) {
  const lab = new Int32Array(space).fill(-1), q = [parse('UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB')];
  lab[keyFn(q[0])] = 0;
  const mv = [];
  for (let h = 0; h < q.length; h++) for (let m = 0; m < 18; m++) {
    const ns = apply(q[h], m), k = keyFn(ns);
    if (lab[k] < 0) { lab[k] = q.length; q.push(ns); }
    mv[h * 18 + m] = lab[k];
  }
  return { lab, n: q.length, mv: Int32Array.from(mv), q };
}

// ---- the 16 symmetries that keep the UD axis: sign flips diag(+-1,+-1,+-1) after an optional 90 deg y turn.
// The sign flips keep every axis, so the 3 axis views share one table.
const symVec = (u, x, y, z) => { if (u & 8) [x, z] = [z, -x]; return [u & 1 ? -x : x, u & 2 ? -y : y, u & 4 ? -z : z]; };
const SD = [], SC = [];
for (let u = 0; u < 16; u++) {
  SD.push(G.map((g) => idxOf([...symVec(u, g[0], g[1], g[2]), ...symVec(u, g[3], g[4], g[5])])));
  SC.push([0, 1, 2, 3, 4, 5].map((f) => { const g = G[9 * f + 4]; return normalFace(...symVec(u, g[3], g[4], g[5])); }));
}
const conj = (st, u) => { const o = new Uint8Array(54), d = SD[u], c = SC[u]; for (let i = 0; i < 54; i++) o[d[i]] = c[st[i]]; return o; };
const conjTable = (C, keyFn) => { const t = new Int32Array(16 * C.n); for (let u = 0; u < 16; u++) for (let i = 0; i < C.n; i++) t[u * C.n + i] = C.lab[keyFn(conj(C.q[i], u))]; return t; };

let TW, FL, SL, NS, NF, twC, slC, twS, twR, P1, FLK, PK, MK, FN;
export const info = {};
// flip label of the conjugate by u of a cube with flip f and slice s: the edge slots permute (PK), and a 90 deg turn
// flips every edge whose kind (slice or not) differs from its slot's kind (MK).
const flipConj = (u, f, s) => FL.lab[PK[u * 4096 + (FLK[f] ^ MK[u * NS + s])]];
export function init() {
  if (TW) return;
  TW = coord(twKey, 6561); FL = coord(flKey, 4096); SL = coord(slKey, 4096); NS = SL.n; NF = FL.n;
  const tm = TW.mv, fm = FL.mv, sm = SL.mv, NT = TW.n;
  info.t0 = Math.round(performance.now()); twC = conjTable(TW, twKey); slC = conjTable(SL, slKey);
  FLK = Int32Array.from(FL.q, flKey);
  const SLK = Int32Array.from(SL.q, slKey);
  // slot permutation of each symmetry, read from the edge slots' reference facelets
  PK = new Int32Array(16 * 4096); MK = new Int32Array(16 * NS);
  for (let u = 0; u < 16; u++) {
    const dst = edges.map((e) => edges.findIndex((e2) => e2.includes(SD[u][e[0]])));
    for (let k = 0; k < 4096; k++) { let v = 0; for (let j = 0; j < 12; j++) if (k >> (11 - j) & 1) v |= 1 << (11 - dst[j]); PK[u * 4096 + k] = v; }
    for (let x = 0; x < NS; x++) MK[u * NS + x] = u & 8 ? SLK[x] ^ SLK[0] : 0;
  }
  // twist representatives: smallest conjugate; twS = sym taking tw to it, twR = rep number
  twS = new Int32Array(NT); twR = new Int32Array(NT).fill(-1);
  const repTw = [], stab = [];
  for (let t = 0; t < NT; t++) {
    let best = t, bs = 0;
    for (let u = 1; u < 16; u++) if (twC[u * NT + t] < best) { best = twC[u * NT + t]; bs = u; }
    twS[t] = bs;
    if (best === t) { twR[t] = repTw.length; repTw.push(t); stab.push([...Array(16).keys()].filter((u) => twC[u * NT + t] === t)); }
  }
  for (let t = 0; t < NT; t++) twR[t] = twR[twC[twS[t] * NT + t]];
  const NR = repTw.length;
  info.reps = NR;
  FN = Int32Array.from(FL.lab, (x) => x * NS);
  // P1: one byte per (rep twist, flip, slice): bits 0-1 exact phase-1 distance mod 3 when <= 9 (3 when >= 10),
  // bits 2-7 the faces with a turn that lowers the distance (canonical frame), filled from every BFS edge.
  info.tP = Math.round(performance.now()); P1 = new Uint8Array(NR * NF * NS).fill(3);
  const SF = SC;
  // set/extend every stabiliser image of canonical entry (r, f, s) reached at code c through a turn of face fc
  const mark = (r, f, s, c, fc) => {
    let fresh = false;
    for (const u of stab[r]) {
      const i = r * NF * NS + FN[PK[u * 4096 + (FLK[f] ^ MK[u * NS + s])]] + slC[u * NS + s], v = P1[i], k = v & 3;
      if (k === 3) { P1[i] = c | 4 << SF[u][fc]; if (u === 0) fresh = true; } else if (k === c) P1[i] = v | 4 << SF[u][fc];
    }
    return fresh;
  };
  P1[0] = 0;
  // frontier entries: rep << 21 | flip key << 9 | slice. Per child: RU gives (child rep, its sym), FKM moves the flip
  // key, FLP/PKK conjugate it to the canonical label/key. Every level is bucketed by table block before writing.
  let cur = new Uint32Array([0]), cn = 1;
  const P = P1, NFS = NF * NS, ns = NS, mk = MK, sc = slC;
  const FKM = new Int32Array(4096 * 18);
  for (let l = 0; l < NF; l++) for (let m = 0; m < 18; m++) FKM[FLK[l] * 18 + m] = FLK[fm[l * 18 + m]];
  const FLP = Int32Array.from(PK, (k) => FL.lab[k]), PKK = PK;
  const RU = new Int32Array(NR * 18);
  for (let r = 0; r < NR; r++) for (let m = 0; m < 18; m++) { const t2 = tm[repTw[r] * 18 + m]; RU[r * 18 + m] = twR[t2] << 4 | twS[t2]; }
  const single = Uint8Array.from(stab, (l) => (l.length === 1 ? 1 : 0));
  const SFB = new Int32Array(16 * 6); for (let u = 0; u < 16; u++) for (let f = 0; f < 6; f++) SFB[u * 6 + f] = 4 << SF[u][f];
  const CH = 1 << 16, BUF = new Int32Array(CH * 18), BIT = new Uint8Array(CH * 18), PKD = new Uint32Array(CH * 18);
  const OUT = new Int32Array(CH * 18), OB = new Uint8Array(CH * 18), OP = new Uint32Array(CH * 18), CNT = new Int32Array(4096);
  for (let d = 0; d < 9; d++) {
    const last = d === 8, nxt = last ? null : new Uint32Array(cn * 15 + 64); let nn = 0;
    const c = (d + 1) % 3;
    for (let q0 = 0; q0 < cn; q0 += CH) {
      let k = 0;
      const q1 = Math.min(cn, q0 + CH);
      for (let q = q0; q < q1; q++) {
        const x = cur[q], rb = (x >>> 21) * 18, fk = ((x >>> 9) & 4095) * 18, s = (x & 511) * 18;
        for (let m = 0; m < 18; m++) {
          const ru = RU[rb + m], u = ru & 15, r2 = ru >> 4, s1 = sm[s + m], us = u * ns, kx = u * 4096 + (FKM[fk + m] ^ mk[us + s1]);
          const f2 = FLP[kx], s2 = sc[us + s1];
          if (!single[r2]) { if (mark(r2, f2, s2, c, SF[u][(m / 3) | 0]) && nxt) nxt[nn++] = (r2 << 21 | PKK[kx] << 9 | s2) >>> 0; continue; }
          BUF[k] = r2 * NFS + f2 * ns + s2; BIT[k] = SFB[u * 6 + ((m / 3) | 0)];
          if (!last) PKD[k] = (r2 << 21 | PKK[kx] << 9 | s2) >>> 0;
          k++;
        }
      }
      if (!k) continue;
      // bucket the writes by table block (counting sort on i >> 21), then apply block by block
      CNT.fill(0);
      for (let e = 0; e < k; e++) CNT[BUF[e] >>> 21]++;
      for (let b = 0, o = 0; b < 4096; b++) { const n = CNT[b]; CNT[b] = o; o += n; }
      if (last) for (let e = 0; e < k; e++) { const i = BUF[e], p = CNT[i >>> 21]++; OUT[p] = i; OB[p] = BIT[e]; }
      else for (let e = 0; e < k; e++) { const i = BUF[e], p = CNT[i >>> 21]++; OUT[p] = i; OB[p] = BIT[e]; OP[p] = PKD[e]; }
      for (let e = 0; e < k; e++) {
        const i = OUT[e], v = P[i], kk = v & 3;
        if (kk === 3) { P[i] = c | OB[e]; if (!last) nxt[nn++] = OP[e]; } else if (kk === c) P[i] = v | OB[e];
      }
    }
    info['d' + (d + 1)] = nn; info['t' + (d + 1)] = Math.round(performance.now());
    cur = nxt; cn = nn;
  }
  // MO[a][u*64 + canonical mask] = the same faces as original-frame faces of axis view a
  MO = [0, 1, 2].map((ax) => {
    const t = new Uint8Array(16 * 64);
    for (let u = 0; u < 16; u++) for (let msk = 0; msk < 64; msk++) {
      let o = 0;
      for (let f = 0; f < 6; f++) { let vf = f; for (let z = 0; z < ax; z++) vf = TC[vf]; if (msk >> SF[u][vf] & 1) o |= 1 << f; }
      t[u * 64 + msk] = o;
    }
    return t;
  });
}
let MO, TB, TU, TV, TM;
export const cfg = { recheck: true };

// code of a raw (twist, flip, slice) coset
const entry = (t, f, s) => { const u = twS[t]; return P1[twR[t] * NF * NS + FN[PK[u * 4096 + (FLK[f] ^ MK[u * NS + s])]] + slC[u * NS + s]]; };
const code = (t, f, s) => entry(t, f, s) & 3;
// original-frame decreasing faces of axis view a's raw coset (t, f, s)
const decOf = (a, t, f, s) => MO[a][twS[t] * 64 + (entry(t, f, s) >> 2)];
// DEC[h*4 + code] = child distance given parent distance h (10 = ">= 10")
const DEC = new Int8Array(44);
for (let h = 0; h <= 10; h++) for (let c = 0; c < 4; c++) DEC[h * 4 + c] = c === 3 ? 10 : [h - 1, h, h + 1].find((x) => x >= 0 && x % 3 === c) ?? 9;
// exact distance (<= 9, else 10) by walking down to the solved coset
function hExact(t, f, s) {
  let c = code(t, f, s), d = 0;
  if (c === 3) return 10;
  const tm = TW.mv, fm = FL.mv, sm = SL.mv;
  while (t | f | s) {
    for (let m = 0; m < 18; m++) {
      const t2 = tm[t * 18 + m], f2 = fm[f * 18 + m], s2 = sm[s * 18 + m];
      if (code(t2, f2, s2) === (c + 2) % 3) { t = t2; f = f2; s = s2; c = (c + 2) % 3; d++; break; }
    }
  }
  return d;
}
const coordsOf = (st) => { const c = []; for (let a = 0; a < 3; a++) { const v = view(st, a); c.push(TW.lab[twKey(v)], FL.lab[flKey(v)], SL.lab[slKey(v)]); } return c; };

// ---- inverse cube. A[h] = position of home facelet h. The inverse's coordinates in axis view a are sums of
// per-position weights over A at fixed home facelets (its U/D corner stickers, edge reference stickers, slice edges).
const DST = P.map((p) => { const d = new Int32Array(54); for (let k = 0; k < 54; k++) d[p[k]] = k; return d; });
const slotOf = new Int32Array(54).fill(-1), idxIn = new Int32Array(54), isRef = new Uint8Array(54);
corners.forEach((l, j) => l.forEach((p, k) => { slotOf[p] = j; idxIn[p] = k; }));
edges.forEach((e, j) => { slotOf[e[0]] = slotOf[e[1]] = j; isRef[e[0]] = 1; });
const baseUD = corners.flat().filter((p) => (((p / 9) | 0) % 3) === 0);
const baseRef = edges.map((e) => e[0]), baseE = edges.filter((e) => G[e[0]][1] === 0).map((e) => e[0]);
const WT0 = Int32Array.from({ length: 54 }, (_, p) => (slotOf[p] >= 0 && G[p].filter((v, k) => k < 3 && v).length === 3 ? idxIn[p] * 3 ** (7 - slotOf[p]) : 0));
const WF0 = Int32Array.from({ length: 54 }, (_, p) => (isRef[p] ? 0 : 1) << (11 - slotOf[p]));
const WS0 = Int32Array.from({ length: 54 }, (_, p) => 1 << (11 - slotOf[p]));
const TDinv = new Int32Array(54); TD.forEach((d, i) => { TDinv[d] = i; });
// per axis: home facelet lists in the original frame and position weights composed with the view map
const INV = [0, 1, 2].map((a) => {
  const fwd = (p) => { for (let t = 0; t < a; t++) p = TD[p]; return p; }, back = (p) => { for (let t = 0; t < a; t++) p = TDinv[p]; return p; };
  const w = (W) => Int32Array.from({ length: 54 }, (_, p) => W[fwd(p)]);
  return { hu: Int32Array.from(baseUD, back), hr: Int32Array.from(baseRef, back), he: Int32Array.from(baseE, back), wt: w(WT0), wf: w(WF0), ws: w(WS0) };
});
const invKeys = (A, a) => {
  const v = INV[a]; let t = 0, f = 0, s = 0;
  for (let k = 0; k < 8; k++) t += v.wt[A[v.hu[k]]];
  for (let k = 0; k < 12; k++) f += v.wf[A[v.hr[k]]];
  for (let k = 0; k < 4; k++) s += v.ws[A[v.he[k]]];
  return [t, f, s];
};

const MAP = [0, 1, 2].map((a) => Array.from({ length: 18 }, (_, m) => mapMove(a, m)));
const isSolved = (st) => { for (let i = 0; i < 54; i++) if (st[i] !== st[i - (i % 9) + 4]) return false; return true; };


// variants of the same problem: k = 0..2 axis rotation, k + 3 = inverse cube rotated (debug/experiments)

// ---- two-phase fallback (Kociemba): phase 1 reaches the UD coset subgroup with the P1 table, phase 2 finishes
// inside it with the 10 moves U, D (any power), R2, L2, F2, B2. Never optimal-proven; finds short answers fast.
const G1M = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const maskOf = (st, l) => l.reduce((k, p) => k | (1 << st[p]), 0);
const udEdges = edges.filter((e) => G[e[0]][1] !== 0), eEdges = edges.filter((e) => G[e[0]][1] === 0);
const cpKey2 = (st) => corners.reduce((k, l) => k * 64 + maskOf(st, l), 0);
const epKey2 = (st) => udEdges.reduce((k, e) => k * 64 + maskOf(st, e), 0);
const spKey2 = (st) => eEdges.reduce((k, e) => k * 64 + maskOf(st, e), 0);
function coord2(keyFn) {
  const q = [parse('UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB')], lab = new Map([[keyFn(q[0]), 0]]), mv = [];
  for (let h = 0; h < q.length; h++) for (let j = 0; j < 10; j++) {
    const ns = apply(q[h], G1M[j]), k = keyFn(ns);
    if (!lab.has(k)) { lab.set(k, q.length); q.push(ns); }
    mv[h * 10 + j] = lab.get(k);
  }
  return { lab, n: q.length, mv: Int32Array.from(mv) };
}
let CP2, EP2, SP2, PC2, PE2;
function init2() {
  if (CP2) return;
  CP2 = coord2(cpKey2); EP2 = coord2(epKey2); SP2 = coord2(spKey2);
  const tab = (A) => {
    const n = A.n * 24, d = new Uint8Array(n).fill(255); d[0] = 0;
    for (let k = 0, more = true; more; k++) {
      more = false;
      for (let i = 0; i < n; i++) if (d[i] === k) {
        const a = ((i / 24) | 0) * 10, b = (i % 24) * 10;
        for (let j = 0; j < 10; j++) { const x = A.mv[a + j] * 24 + SP2.mv[b + j]; if (d[x] === 255) { d[x] = k + 1; more = true; } }
      }
    }
    return d;
  };
  PC2 = tab(CP2); PE2 = tab(EP2);
}
export const stats2 = { nodes: 0 };
export function twoPhase(s, opt = {}) {
  init(); init2();
  const st0 = parse(s), maxN = opt.maxNodes ?? Infinity, stopAt = opt.stopAt ?? 0;
  let best = opt.best ?? (opt.maxLen ?? 22) + 1, bestPath = null;
  stats2.nodes = 0;
  if (isSolved(st0)) return '';
  const c0 = coordsOf(st0), tm = TW.mv, fm = FL.mv, sm = SL.mv;
  const path = new Int32Array(40);
  let p, out = false;
  const dfs2 = (cp, ep, sp, g, L, last) => {
    if (cp === 0 && ep === 0 && sp === 0) return g === L;
    for (let j = 0; j < 10; j++) {
      const m = G1M[j], f = (m / 3) | 0;
      if (f === last || f === last - 3) continue;
      const a = CP2.mv[cp * 10 + j], b = EP2.mv[ep * 10 + j], c = SP2.mv[sp * 10 + j];
      if (Math.max(PC2[a * 24 + c], PE2[b * 24 + c]) > L - g - 1) continue;
      stats2.nodes++;
      path[g] = m;
      if (dfs2(a, b, c, g + 1, L, f)) return true;
    }
    return false;
  };
  // phase 1 tracks all 3 axes: axis 0 drives the subgroup search, all three bound the total length (< best)
  const C = new Int32Array(9 * 40), H = new Int32Array(3 * 40), K = new Int32Array(3 * 40), M1 = MAP[1], M2 = MAP[2];
  C.set(c0, 0);
  for (let a = 0; a < 3; a++) { H[a] = hExact(c0[3 * a], c0[3 * a + 1], c0[3 * a + 2]); K[a] = decOf(a, c0[3 * a], c0[3 * a + 1], c0[3 * a + 2]); }
  if (!TB) { const NT = TW.n; TB = new Int32Array(NT); TU = new Int32Array(NT); TV = new Int32Array(NT); TM = new Int32Array(NT); for (let t = 0; t < NT; t++) { TB[t] = twR[t] * NF * NS; TU[t] = twS[t] * 4096; TV[t] = twS[t] * NS; TM[t] = twS[t] * 64; } }
  const P = P1, dec = DEC, MO0 = MO[0], MO1 = MO[1], MO2 = MO[2], SC = slC, FNk = FN, PKk = PK, FLKk = FLK, MKk = MK;
  const ZI = new Int32Array(18 * 40), ZE = new Int32Array(18 * 40), W = new Int32Array(18 * 40 * 16);
  const dfs1 = (g, last) => {
    if (++stats2.nodes > maxN) { out = true; return; }
    const o = g * 9, oh = g * 3;
    if (g === p) {
      if (H[oh] !== 0) return;
      const lm = path[p - 1], lf = (lm / 3) | 0;
      if (p > 0 && (lf === 0 || lf === 3 || lm % 3 === 1)) return; // last phase-1 move must leave the subgroup
      let st = st0; for (let k = 0; k < p; k++) st = apply(st, path[k]);
      const cp = CP2.lab.get(cpKey2(st)), ep = EP2.lab.get(epKey2(st)), sp = SP2.lab.get(spKey2(st));
      for (let L = Math.max(PC2[cp * 24 + sp], PE2[ep * 24 + sp], H[oh + 1], H[oh + 2]); p + L < best; L++) {
        if (dfs2(cp, ep, sp, p, p + L, lf)) { best = p + L; bestPath = Array.from(path.subarray(0, best)); if (best <= stopAt) out = true; break; }
      }
      return;
    }
    const RECHECK = cfg.recheck, n = o + 9, nh = oh + 3, lim1 = p - g - 1, limT = best - 2 - g, H0 = H[oh], H1 = H[oh + 1], H2 = H[oh + 2];
    // no child can get back within bounds; an axis just at its bound + 1 must drop: only its decreasing faces
    if (H0 > lim1 + 1 || H1 > limT + 1 || H2 > limT + 1) return;
    let allow = 63;
    if (H0 === lim1 + 1 && H0 <= 9) allow &= K[oh];
    if (H1 === limT + 1 && H1 <= 9) allow &= K[oh + 1];
    if (H2 === limT + 1 && H2 <= 9) allow &= K[oh + 2];
    // batched per axis (independent table loads overlap), children kept in move order
    const Z = g * 18, a0 = C[o] * 18, b0 = C[o + 1] * 18, c0 = C[o + 2] * 18;
    let nz = 0;
    for (let m = 0; m < 18; m++) {
      const fc = (m / 3) | 0;
      if (fc === last || fc === last - 3 || !((allow >> fc) & 1)) { m += 2; continue; }
      const t = tm[a0 + m], f = fm[b0 + m], s = sm[c0 + m], w = (Z + nz) * 16;
      W[w] = t; W[w + 1] = f; W[w + 2] = s; W[w + 15] = m;
      ZI[Z + nz++] = TB[t] + FNk[PKk[TU[t] + (FLKk[f] ^ MKk[TV[t] + s])]] + SC[TV[t] + s];
    }
    for (let z = 0; z < nz; z++) ZE[Z + z] = P[ZI[Z + z]];
    let n1 = 0;
    const a1 = C[o + 3] * 18, b1 = C[o + 4] * 18, c1 = C[o + 5] * 18;
    for (let z = 0; z < nz; z++) {
      const e = ZE[Z + z], x = dec[H0 * 4 + (e & 3)];
      if (x > lim1) continue;
      const w = (Z + z) * 16, y = Z + n1++, w2 = y * 16;
      if (w2 !== w) { W[w2] = W[w]; W[w2 + 1] = W[w + 1]; W[w2 + 2] = W[w + 2]; W[w2 + 15] = W[w + 15]; }
      W[w2 + 9] = x; W[w2 + 12] = MO0[TM[W[w2]] + (e >> 2)];
      const mm = M1[W[w2 + 15]], t = tm[a1 + mm], f = fm[b1 + mm], s = sm[c1 + mm];
      W[w2 + 3] = t; W[w2 + 4] = f; W[w2 + 5] = s;
      ZI[y] = TB[t] + FNk[PKk[TU[t] + (FLKk[f] ^ MKk[TV[t] + s])]] + SC[TV[t] + s];
    }
    for (let z = 0; z < n1; z++) ZE[Z + z] = P[ZI[Z + z]];
    let n2 = 0;
    const a2 = C[o + 6] * 18, b2 = C[o + 7] * 18, c2 = C[o + 8] * 18;
    for (let z = 0; z < n1; z++) {
      const e = ZE[Z + z], x = dec[H1 * 4 + (e & 3)];
      if (x > limT) continue;
      const w = (Z + z) * 16, y = Z + n2++, w2 = y * 16;
      if (w2 !== w) for (let q = 0; q < 16; q++) W[w2 + q] = W[w + q];
      W[w2 + 10] = x; W[w2 + 13] = MO1[TM[W[w2 + 3]] + (e >> 2)];
      const mm = M2[W[w2 + 15]], t = tm[a2 + mm], f = fm[b2 + mm], s = sm[c2 + mm];
      W[w2 + 6] = t; W[w2 + 7] = f; W[w2 + 8] = s;
      ZI[y] = TB[t] + FNk[PKk[TU[t] + (FLKk[f] ^ MKk[TV[t] + s])]] + SC[TV[t] + s];
    }
    for (let z = 0; z < n2; z++) ZE[Z + z] = P[ZI[Z + z]];
    for (let z = 0; z < n2; z++) {
      const e = ZE[Z + z], x2 = dec[H2 * 4 + (e & 3)], w = (Z + z) * 16, lt = RECHECK ? best - 2 - g : limT;
      // best may have dropped since the batch: re-check the total bound
      if (x2 > lt || W[w + 10] > lt) continue;
      for (let q = 0; q < 9; q++) C[n + q] = W[w + q];
      H[nh] = W[w + 9]; H[nh + 1] = W[w + 10]; H[nh + 2] = x2;
      K[nh] = W[w + 12]; K[nh + 1] = W[w + 13]; K[nh + 2] = MO2[TM[W[w + 6]] + (e >> 2)];
      const m = W[w + 15];
      path[g] = m;
      dfs1(g + 1, (m / 3) | 0);
      if (out) return;
    }
  };
  const h0 = H[0];
  // opt.p: search phase-1 length p only (callers interleave directions by p, sharing best through opt.best)
  if (opt.p !== undefined) { p = opt.p; if (p >= h0 && p < best) dfs1(0, -9); } else for (p = h0; p < best && !out; p++) dfs1(0, -9);
  return bestPath && bestPath.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' ');
}
// two-phase from each of the 3 axis views (a different subgroup each time), a third of the budget each; keeps the
// shortest, and each later view only looks for something shorter than the best so far
export function twoPhase3(s, opt = {}) {
  const st = parse(s), B = (opt.maxNodes ?? 3e6) / 3, stopAt = opt.stopAt ?? 0;
  let best = null, len = (opt.maxLen ?? 22) + 1, nodes = 0;
  for (let a = 0; a < 3 && len > stopAt; a++) {
    const back = []; for (let m = 0; m < 18; m++) back[mapMove(a, m)] = m;
    const r = twoPhase(str(view(st, a)), { maxNodes: B, stopAt, maxLen: len - 1 });
    nodes += stats2.nodes;
    if (r !== null) { const ms = r ? r.split(' ').map((x) => back[FACES.indexOf(x[0]) * 3 + (x[1] === '2' ? 1 : x[1] === "'" ? 2 : 0)]) : []; best = ms.map((m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]).join(' '); len = ms.length; }
  }
  stats2.nodes = nodes;
  return best;
}
// inverse cube: the sticker now at i came from home facelet h (same cubie colours, same colour); the inverse puts
// the sticker of i's colour back where h is: inv[h] = colour of home facelet i
let HOME;
export function invert(st) {
  if (!HOME) {
    HOME = new Map();
    for (let i = 0; i < 54; i++) if (i % 9 !== 4) { const k = pos(i); HOME.has(k) || HOME.set(k, []); HOME.get(k).push(i); }
  }
  const o = new Uint8Array(54), bySet = new Map();
  for (const l of HOME.values()) bySet.set(l.map((h) => (h / 9) | 0).sort().join(), l);
  for (let i = 0; i < 54; i++) {
    if (i % 9 === 4) { o[i] = st[i]; continue; }
    const slot = HOME.get(pos(i)), home = bySet.get(slot.map((j) => st[j]).sort().join());
    o[home.find((h) => ((h / 9) | 0) === st[i])] = (i / 9) | 0;
  }
  return o;
}
// three views of the cube, then of its inverse (a solution of the inverse, reversed and inverted, solves the cube)
export function twoPhase6(s, opt = {}) {
  const B = (opt.maxNodes ?? 3e6) / 2, stopAt = opt.stopAt ?? 0;
  let best = twoPhase3(s, { maxNodes: B, stopAt, maxLen: opt.maxLen }), nodes = stats2.nodes;
  const len = best === null ? (opt.maxLen ?? 22) + 1 : best ? best.split(' ').length : 0;
  if (len > stopAt) {
    const r = twoPhase3(str(invert(parse(s))), { maxNodes: B, stopAt, maxLen: len - 1 });
    nodes += stats2.nodes;
    if (r !== null) best = r.split(' ').reverse().map((x) => x[0] + (x[1] === '2' ? '2' : x[1] === "'" ? '' : "'")).join(' ');
  }
  stats2.nodes = nodes;
  return best;
}
// six directions (3 axis views of the cube and of its inverse) interleaved by phase-1 length, as min2phase does:
// every direction tries length p before any tries p + 1, all sharing one budget and the best length found

// ---- entry: answers every cube of /input in one run, budgeted by node counts (never the clock)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input', OUTD = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const BUDGET = 2e6;
init();
for (const id of readdirSync(IN).sort()) {
  const cube = readFileSync(`${IN}/${id}/cube.txt`, 'utf8').trim();
  // six two-phase directions share the budget; should none finish within 24 moves, retry with twice the budget
  let sol = null;
  for (let b = BUDGET; sol === null; b *= 2) sol = twoPhase6(cube, { maxNodes: b, maxLen: 24 });
  mkdirSync(`${OUTD}/${id}`, { recursive: true });
  writeFileSync(`${OUTD}/${id}/solution.txt`, sol + '\n');
}
