// Nonogram solver: complete DP line analysis (forced cells + feasible block
// starts) + propagation + placement probing + iterative depth-first search
// branching on block placements, with component decomposition. Work is
// budgeted by counted line-solver calls, never by the clock, so two
// executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const DEBUG = process.env.MAKEFUN_DEBUG === '1';

// Cell values: 0 unknown, 1 filled, 2 empty.

// ---------- complete line analysis (DP over clue automaton) ----------
// State (j, r): j = current block index, r = length of the open run of block j.
// Encoded id = j*128 + r (r <= 70 < 128). The DP walks only active states.
function buildLine(clue) {
  const k = clue.length;
  const ids = [], n1s = [], n0s = [];
  const slotOf = new Map();
  for (let j = 0; j <= k; j++) {
    const maxr = j < k ? clue[j] : 0;
    for (let r = 0; r <= maxr; r++) {
      slotOf.set(j * 128 + r, ids.length);
      ids.push(j * 128 + r);
      n1s.push(j < k && r < clue[j] ? j * 128 + (r + 1) : -1);
      n0s.push(r === 0 ? j * 128 : r === clue[j] ? (j + 1) * 128 : -1);
    }
  }
  const S = (k + 1) * 128;
  const acceptIds = [k * 128];
  if (k >= 1) acceptIds.push((k - 1) * 128 + clue[k - 1]);
  return {
    clue, k, S, slotOf, acceptIds,
    ids: Int32Array.from(ids), n1s: Int32Array.from(n1s), n0s: Int32Array.from(n0s),
  };
}

let markF = new Int32Array(0);
let bPar = [new Int32Array(0), new Int32Array(0)];
let genF = 0, genB = 0;
const activeF = [], activeB = [];
function ensureScratch(S) {
  if (markF.length < S) { markF = new Int32Array(S); bPar = [new Int32Array(S), new Int32Array(S)]; }
  while (activeF.length < 72) { activeF.push([]); activeB.push([]); }
}

// Analyzes one line exactly: out[i] = value cell i takes in every completion
// (0 when undetermined); starts[j] = feasible start positions of block j.
// Returns false when the line has no completion.
function analyzeLineDP(line, cells, n, out, starts) {
  const { clue, k, S, slotOf, acceptIds, ids, n1s, n0s } = line;
  ensureScratch(S);
  if (genF > 1000000) { markF.fill(0); bPar[0].fill(0); bPar[1].fill(0); genF = 0; genB = 0; }
  genF++; genB++;
  const reach0 = new Uint8Array(k * (n + 1)); // (j,0) active at position s
  const reachC = new Uint8Array(k * (n + 1)); // (j,clue[j]) can complete from position s
  // forward
  activeF[0].length = 0;
  activeF[0].push(slotOf.get(0));
  markF[0] = genF * 1000 + 0;
  if (k > 0) reach0[0] = 1;
  for (let i = 0; i < n; i++) {
    const cur = activeF[i], nxt = activeF[i + 1];
    nxt.length = 0;
    const cv = cells[i], stamp = genF * 1000 + i + 1;
    for (let a = 0; a < cur.length; a++) {
      const s = cur[a];
      if (cv !== 2 && n1s[s] >= 0 && markF[n1s[s]] !== stamp) {
        markF[n1s[s]] = stamp; nxt.push(slotOf.get(n1s[s]));
      }
      if (cv !== 1 && n0s[s] >= 0 && markF[n0s[s]] !== stamp) {
        markF[n0s[s]] = stamp; nxt.push(slotOf.get(n0s[s]));
      }
    }
    if (nxt.length === 0) return false;
    for (let a = 0; a < nxt.length; a++) {
      const id = ids[nxt[a]];
      if (id % 128 === 0 && id / 128 < k) reach0[(id / 128) * (n + 1) + i + 1] = 1;
    }
  }
  // accept check + backward seeds; bPar[p%2][id] === genB*1000+p iff the
  // state is completable at position p (parity arrays keep p and p+1 apart).
  activeB[n].length = 0;
  let anyAccept = false;
  const stampN = genB * 1000 + n;
  for (const id of acceptIds) {
    if (markF[id] === genF * 1000 + n) anyAccept = true;
    if (bPar[n % 2][id] !== stampN) { bPar[n % 2][id] = stampN; activeB[n].push(slotOf.get(id)); }
  }
  if (!anyAccept) return false;
  for (const id of acceptIds) {
    const j = (id / 128) | 0;
    if (j < k && id % 128 === clue[j]) reachC[j * (n + 1) + n] = 1;
  }
  // backward: a forward-reachable state at i completes iff a transition
  // lands in a completable state at i+1. out[i] is computed here too, while
  // both positions' membership stamps are still live.
  for (let i = n - 1; i >= 0; i--) {
    const cur = activeB[i];
    cur.length = 0;
    const cv = cells[i], stamp = genB * 1000 + i, stampNext = genB * 1000 + i + 1;
    const par = bPar[i % 2], parNext = bPar[(i + 1) % 2];
    const fcur = activeF[i];
    for (let a = 0; a < fcur.length; a++) {
      const s = fcur[a];
      const ok1 = cv !== 2 && n1s[s] >= 0 && parNext[n1s[s]] === stampNext;
      const ok0 = cv !== 1 && n0s[s] >= 0 && parNext[n0s[s]] === stampNext;
      if (ok1 || ok0) {
        const id = ids[s];
        if (par[id] !== stamp) { par[id] = stamp; cur.push(s); }
        const j = (id / 128) | 0;
        if (j < k && id % 128 === clue[j]) reachC[j * (n + 1) + i] = 1;
      }
    }
    if (cur.length === 0) return false;
    let can1 = false, can0 = false;
    for (let a = 0; a < cur.length; a++) {
      const s = cur[a];
      if (cv !== 2 && n1s[s] >= 0 && parNext[n1s[s]] === stampNext) can1 = true;
      if (cv !== 1 && n0s[s] >= 0 && parNext[n0s[s]] === stampNext) can0 = true;
      if (can1 && can0) break;
    }
    if (!can1 && !can0) return false;
    out[i] = can1 ? (can0 ? cv : 1) : 2;
  }
  // feasible block starts
  for (let j = 0; j < k; j++) {
    const c = clue[j], arr = [], base = j * (n + 1);
    for (let s = 0; s + c <= n; s++) {
      if (!reach0[base + s] || !reachC[base + s + c]) continue;
      let blocked = false;
      for (let i = s; i < s + c; i++) if (cells[i] === 2) { blocked = true; break; }
      if (!blocked) arr.push(s);
    }
    starts[j] = arr;
  }
  starts.length = k;
  return true;
}

// ---------- puzzle ----------
function makePuzzle(W, H, rowClues, colClues) {
  const lines = [];
  for (let r = 0; r < H; r++) lines.push(buildLine(rowClues[r]));
  for (let c = 0; c < W; c++) lines.push(buildLine(colClues[c]));
  return {
    W, H, rowClues, colClues, lines,
    scratch: new Int8Array(Math.max(W, H)),
    out: new Int8Array(Math.max(W, H)),
    starts: [],
    codes: new Array(Math.max(W, H)),
    queue: [], inq: new Uint8Array(H + W),
    rowFirst: new Int32Array(H), colFirst: new Int32Array(W), lineSeen: new Uint8Array(H + W),
    caches: lines.map(() => new Map()),
    work: 0, hits: 0, misses: 0, budget: 0, budgetOut: false,
    nodes: 0, probes: 0, props: 0, restarts: 0,
    rngState: 1, noise: 0, restart: false, nodeLimit: Infinity, nodeBase: 0, bpNoise: 0, bpT: 5, bpBatch: 250, bpRounds: 28, bpDamp: 0.3, bpProbeCells: false,
  };
}

function analyzeCached(pz, li) {
  const { W, H, scratch, out, codes } = pz;
  const n = li < H ? W : H;
  codes.length = n;
  for (let i = 0; i < n; i++) codes[i] = scratch[i] + 1;
  const key = String.fromCharCode.apply(null, codes);
  const cache = pz.caches[li];
  const hit = cache.get(key);
  if (hit !== undefined) { pz.work += 1; pz.hits++; return hit; }
  pz.work += 8; pz.misses++;
  let res = null;
  if (analyzeLineDP(pz.lines[li], scratch, n, out, pz.starts)) {
    const cells = new Int8Array(n);
    cells.set(out.subarray(0, n));
    res = { cells, starts: pz.starts.map((a) => a.slice()) };
  }
  if (cache.size > 80000) cache.clear();
  cache.set(key, res);
  return res;
}

function extractLine(pz, grid, li) {
  const { W, H, scratch } = pz;
  if (li < H) {
    const base = li * W;
    for (let x = 0; x < W; x++) scratch[x] = grid[base + x];
  } else {
    const c = li - H;
    for (let y = 0; y < H; y++) scratch[y] = grid[y * W + c];
  }
}

function setCell(pz, st, idx, v, seeds) {
  const { W, H } = pz;
  if (st.grid[idx] === v) return true;
  if (st.grid[idx] !== 0) return false;
  st.grid[idx] = v;
  st.unknowns--;
  seeds.push((idx / W) | 0, H + (idx % W));
  return true;
}

// Propagates forced cells to a fixed point. seeds = line indices to start
// from, or null for all lines. Returns false on contradiction.
function propagate(pz, st, seeds) {
  pz.props++;
  const { W, H, queue, inq } = pz;
  const grid = st.grid;
  queue.length = 0;
  if (seeds === null) {
    for (let li = 0; li < H + W; li++) { queue.push(li); inq[li] = 1; }
  } else {
    for (const li of seeds) if (!inq[li]) { queue.push(li); inq[li] = 1; }
  }
  while (queue.length > 0) {
    const li = queue.pop();
    inq[li] = 0;
    extractLine(pz, grid, li);
    const res = analyzeCached(pz, li);
    if (res === null) { queue.length = 0; inq.fill(0); return false; }
    const cells = res.cells;
    if (li < H) {
      const base = li * W;
      for (let x = 0; x < W; x++) {
        const v = cells[x], idx = base + x;
        if (v !== 0 && grid[idx] === 0) {
          grid[idx] = v; st.unknowns--;
          const cl = H + x;
          if (!inq[cl]) { queue.push(cl); inq[cl] = 1; }
        }
      }
    } else {
      const c = li - H;
      for (let y = 0; y < H; y++) {
        const v = cells[y], idx = y * W + c;
        if (v !== 0 && grid[idx] === 0) {
          grid[idx] = v; st.unknowns--;
          if (!inq[y]) { queue.push(y); inq[y] = 1; }
        }
      }
    }
  }
  return true;
}

function lineUnknowns(pz, grid) {
  const { W, H } = pz;
  const rowU = new Int32Array(H), colU = new Int32Array(W);
  for (let y = 0; y < H; y++) {
    const base = y * W;
    for (let x = 0; x < W; x++) if (grid[base + x] === 0) { rowU[y]++; colU[x]++; }
  }
  return { rowU, colU };
}

// Sets block j of line li at start s in st (cells + bounding empties).
function applyPlacement(pz, st, li, j, s, seeds) {
  const { W, H } = pz;
  const c = pz.lines[li].clue[j];
  const n = li < H ? W : H;
  const idxOf = (p) => (li < H ? li * W + p : p * W + (li - H));
  if (s > 0 && !setCell(pz, st, idxOf(s - 1), 2, seeds)) return false;
  for (let p = s; p < s + c; p++) if (!setCell(pz, st, idxOf(p), 1, seeds)) return false;
  if (s + c < n && !setCell(pz, st, idxOf(s + c), 2, seeds)) return false;
  seeds.push(li);
  return true;
}

// Deterministic PRNG (mulberry32) for restart diversification.
function rngNext(pz) {
  pz.rngState = (pz.rngState + 0x6D2B79F5) >>> 0;
  let t = pz.rngState;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}

// Per-line "need" ratios: filled cells still required / unknown cells.
// A placement whose cells land on high-need perpendicular lines is likelier
// to belong to the planted solution.
function lineNeeds(pz, grid) {
  const { W, H, rowClues, colClues } = pz;
  const rowNeed = new Float64Array(H), colNeed = new Float64Array(W);
  const rowReq = new Int32Array(H), colReq = new Int32Array(W);
  const rowU = new Int32Array(H), colU = new Int32Array(W);
  for (let y = 0; y < H; y++) { let s = 0; for (const c of rowClues[y]) s += c; rowReq[y] = s; }
  for (let x = 0; x < W; x++) { let s = 0; for (const c of colClues[x]) s += c; colReq[x] = s; }
  for (let y = 0; y < H; y++) {
    const base = y * W;
    for (let x = 0; x < W; x++) {
      const v = grid[base + x];
      if (v === 1) { rowReq[y]--; colReq[x]--; }
      else if (v === 0) { rowU[y]++; colU[x]++; }
    }
  }
  for (let y = 0; y < H; y++) rowNeed[y] = rowU[y] > 0 ? rowReq[y] / rowU[y] : 0;
  for (let x = 0; x < W; x++) colNeed[x] = colU[x] > 0 ? colReq[x] / colU[x] : 0;
  return { rowNeed, colNeed };
}

function startScore(pz, needs, li, j, s) {
  const { W, H } = pz;
  const c = pz.lines[li].clue[j];
  const n = li < H ? W : H;
  const perp = li < H ? needs.colNeed : needs.rowNeed;
  let sc = 0;
  for (let p = s; p < s + c; p++) sc += perp[p];
  if (s > 0) sc -= perp[s - 1];
  if (s + c < n) sc -= perp[s + c];
  return sc;
}

// Block (line, j) with the fewest feasible starts >= 2 among the given lines;
// ties broken by the widest guidance-score spread. Starts eliminated by
// probing on this search path (ctx.forbid) are filtered out; a block left
// with one start is returned as forced; zero starts is a contradiction.
function pickBlock(pz, st, compLines, ctx) {
  let minCnt = Infinity;
  const cand = [];
  for (const li of compLines) {
    extractLine(pz, st.grid, li);
    const res = analyzeCached(pz, li);
    if (res === null) continue;
    for (let j = 0; j < res.starts.length; j++) {
      if (ctx.resolved.has(li * 64 + j)) continue;
      let starts = res.starts[j];
      if (ctx.forbid.size > 0) {
        starts = starts.filter((s) => !ctx.forbid.has((li * 64 + j) * 128 + s));
      }
      if (starts.length === 0) return { contra: true };
      if (starts.length === 1) return { li, j, starts, forced: true };
      if (starts.length < minCnt) { minCnt = starts.length; cand.length = 0; cand.push({ li, j, starts }); }
      else if (starts.length === minCnt) cand.push({ li, j, starts });
    }
  }
  if (cand.length === 0) return null;
  const needs = lineNeeds(pz, st.grid);
  let best = null, bestSpread = -Infinity;
  for (const cd of cand) {
    cd.scores = cd.starts.map((s) => startScore(pz, needs, cd.li, cd.j, s));
    let mn = Infinity, mx = -Infinity;
    for (const v of cd.scores) { if (v < mn) mn = v; if (v > mx) mx = v; }
    const spread = mx - mn;
    if (spread > bestSpread) { bestSpread = spread; best = cd; }
  }
  return best;
}

// Probes each start of the picked block: eliminates contradicting starts
// (recorded in ctx.forbid for this search path), applies deductions common
// to all surviving placements (mutates st).
// Returns {progress, survivors:[{s, st2}], contra}.
function probeBlock(pz, st, pick, ctx) {
  pz.probes++;
  const before = st.unknowns;
  const survivors = [];
  const survived = new Set();
  let common = null;
  for (const s of pick.starts) {
    if (pz.work > pz.budget) { pz.budgetOut = true; break; }
    const st2 = { grid: Int8Array.from(st.grid), unknowns: st.unknowns };
    const seeds = [];
    let ok = applyPlacement(pz, st2, pick.li, pick.j, s, seeds);
    if (ok) ok = propagate(pz, st2, seeds);
    if (!ok) continue;
    survivors.push({ s, st2 });
    survived.add(s);
    if (common === null) common = Int8Array.from(st2.grid);
    else for (let i = 0; i < common.length; i++) if (common[i] !== st2.grid[i]) common[i] = 0;
  }
  let eliminated = 0;
  for (const s of pick.starts) {
    if (!survived.has(s)) { ctx.forbid.add((pick.li * 64 + pick.j) * 128 + s); eliminated++; }
  }
  let progress = eliminated > 0;
  if (survivors.length === 1) {
    st.grid.set(survivors[0].st2.grid);
    st.unknowns = survivors[0].st2.unknowns;
    ctx.resolved.add(pick.li * 64 + pick.j);
    progress = true;
  } else if (survivors.length > 1 && common !== null) {
    const seeds = [];
    for (let i = 0; i < st.grid.length; i++) {
      if (st.grid[i] === 0 && common[i] !== 0 && setCell(pz, st, i, common[i], seeds)) progress = true;
    }
    if (progress && !propagate(pz, st, seeds)) return { progress: false, survivors, contra: true };
  }
  pz.probeGain = (pz.probeGain || 0) + (before - st.unknowns);
  return { progress, survivors, contra: false };
}

// Connected components of unknown cells linked by shared rows/columns.
function componentsOf(pz, cells) {
  const { W, rowFirst, colFirst } = pz;
  const m = cells.length;
  const parent = new Int32Array(m);
  for (let i = 0; i < m; i++) parent[i] = i;
  const find = (a) => {
    while (parent[a] !== a) { parent[a] = parent[parent[a]]; a = parent[a]; }
    return a;
  };
  rowFirst.fill(-1);
  colFirst.fill(-1);
  for (let i = 0; i < m; i++) {
    const idx = cells[i], y = (idx / W) | 0, x = idx % W;
    if (rowFirst[y] >= 0) { const ra = find(i), rb = find(rowFirst[y]); if (ra !== rb) parent[ra] = rb; }
    else rowFirst[y] = i;
    if (colFirst[x] >= 0) { const ra = find(i), rb = find(colFirst[x]); if (ra !== rb) parent[ra] = rb; }
    else colFirst[x] = i;
  }
  const groups = new Map();
  for (let i = 0; i < m; i++) {
    const r = find(i);
    let g = groups.get(r);
    if (!g) { g = []; groups.set(r, g); }
    g.push(cells[i]);
  }
  return [...groups.values()].sort((a, b) => a.length - b.length);
}

function compLinesOf(pz, cells) {
  const { W, H, lineSeen } = pz;
  lineSeen.fill(0);
  const out = [];
  for (const idx of cells) {
    const y = (idx / W) | 0, x = H + (idx % W);
    if (!lineSeen[y]) { lineSeen[y] = 1; out.push(y); }
    if (!lineSeen[x]) { lineSeen[x] = 1; out.push(x); }
  }
  return out;
}

function openCells(st, cells) {
  return cells.filter((idx) => st.grid[idx] === 0);
}

// Processes one search node (single component, st propagated): placement
// probing until it stalls. Returns one of:
//  {kind:'solved'} {kind:'fail'} {kind:'split', comps}
//  {kind:'branch', branches:[st2,...]} (children already propagated)
function nodeProcess(pz, st, cells, open0, ctx) {
  let open = open0;
  for (;;) {
    pz.nodes++;
    if (open.length === 0) return { kind: 'solved' };
    if (pz.work > pz.budget) { pz.budgetOut = true; return { kind: 'fail' }; }
    if (pz.nodes - pz.nodeBase > pz.nodeLimit) { pz.restart = true; return { kind: 'fail' }; }
    const pick = pickBlock(pz, st, compLinesOf(pz, open), ctx);
    if (pick !== null && pick.contra) return { kind: 'fail' };
    if (pick === null) {
      // No block with >= 2 starts: branch on a single cell.
      const branches = cellBranches(pz, st, open);
      return branches.length ? { kind: 'branch', branches } : { kind: 'fail' };
    }
    if (pick.forced) {
      const seeds = [];
      if (!applyPlacement(pz, st, pick.li, pick.j, pick.starts[0], seeds)) return { kind: 'fail' };
      ctx.resolved.add(pick.li * 64 + pick.j);
      if (!propagate(pz, st, seeds)) return { kind: 'fail' };
      open = openCells(st, cells);
      if (open.length === 0) return { kind: 'solved' };
      const comps = componentsOf(pz, open);
      if (comps.length > 1) return { kind: 'split', comps };
      continue;
    }
    if (pick.starts.length <= 8) {
      const r = probeBlock(pz, st, pick, ctx);
      if (r.contra || r.survivors.length === 0) return { kind: 'fail' };
      if (r.progress) {
        open = openCells(st, cells);
        if (open.length === 0) return { kind: 'solved' };
        const comps = componentsOf(pz, open);
        if (comps.length > 1) return { kind: 'split', comps };
        continue;
      }
      const scoreOf = new Map(pick.starts.map((s, i) => [s, pick.scores[i]]));
      const branches = r.survivors
        .sort((a, b) => (scoreOf.get(b.s) + (rngNext(pz) - 0.5) * pz.noise) - (scoreOf.get(a.s) + (rngNext(pz) - 0.5) * pz.noise))
        .map((x) => x.st2);
      return { kind: 'branch', branches, pick };
    }
    // Many starts: branch lazily, best guidance score first.
    return { kind: 'branchLazy', pick };
  }
}

function cellBranches(pz, st, open) {
  const { W, H } = pz;
  const { rowU, colU } = lineUnknowns(pz, st.grid);
  let best = -1, bestKey = Infinity;
  for (const idx of open) {
    const key = rowU[(idx / W) | 0] * colU[idx % W];
    if (key < bestKey) { bestKey = key; best = idx; }
  }
  const out = [];
  for (const v of [1, 2]) {
    const st2 = { grid: Int8Array.from(st.grid), unknowns: st.unknowns };
    const seeds = [];
    setCell(pz, st2, best, v, seeds);
    if (propagate(pz, st2, seeds)) out.push(st2);
  }
  return out;
}

// Iterative DFS. Frame modes: enter -> (comps | branch | done).
function newFrame(st, cells, ctx) {
  return { st, cells, mode: 'enter', comps: null, ci: 0, branches: null, bi: 0, pick: null, order: null, ctx };
}
function childCtx(ctx) {
  return { forbid: new Set(ctx.forbid), resolved: new Set(ctx.resolved) };
}
function search(pz, rootSt, rootCells) {
  const stack = [newFrame(rootSt, rootCells, { forbid: new Set(), resolved: new Set() })];
  let childOk = false, childSt = null;
  while (stack.length > 0) {
    const fr = stack[stack.length - 1];
    if (fr.mode === 'enter') {
      const open = openCells(fr.st, fr.cells);
      if (open.length === 0) {
        stack.pop(); childOk = true; childSt = fr.st;
        if (stack.length === 0) return fr.st;
        continue;
      }
      const comps = componentsOf(pz, open);
      if (comps.length > 1) {
        fr.mode = 'comps'; fr.comps = comps; fr.ci = 0;
        stack.push(newFrame(fr.st, comps[0], childCtx(fr.ctx)));
        continue;
      }
      const r = nodeProcess(pz, fr.st, fr.cells, open, fr.ctx);
      if (r.kind === 'solved') {
        stack.pop(); childOk = true; childSt = fr.st;
        if (stack.length === 0) return fr.st;
      } else if (r.kind === 'fail') {
        stack.pop(); childOk = false; childSt = null;
        if (stack.length === 0) return null;
      } else if (r.kind === 'split') {
        fr.mode = 'comps'; fr.comps = r.comps; fr.ci = 0;
        stack.push(newFrame(fr.st, r.comps[0], childCtx(fr.ctx)));
      } else if (r.kind === 'branch') {
        fr.mode = 'branch'; fr.branches = r.branches; fr.bi = 0; fr.pick = r.pick || null;
        const cctx = childCtx(fr.ctx);
        if (fr.pick) cctx.resolved.add(fr.pick.li * 64 + fr.pick.j);
        stack.push(newFrame(r.branches[0], fr.cells, cctx));
      } else if (r.kind === 'branchLazy') {
        fr.mode = 'branchLazy'; fr.pick = r.pick;
        const idx = r.pick.starts.map((s, i) => i);
        idx.sort((a, b) => (r.pick.scores[b] + (rngNext(pz) - 0.5) * pz.noise) - (r.pick.scores[a] + (rngNext(pz) - 0.5) * pz.noise));
        fr.order = idx.map((i) => r.pick.starts[i]);
        fr.bi = 0;
        if (!pushLazyBranch(pz, stack, fr)) {
          stack.pop(); childOk = false; childSt = null;
          if (stack.length === 0) return null;
        }
      }
    } else if (fr.mode === 'comps') {
      if (!childOk) {
        stack.pop(); childOk = false; childSt = null;
        if (stack.length === 0) return null;
        continue;
      }
      fr.st = childSt;
      fr.ci++;
      if (fr.ci >= fr.comps.length) {
        stack.pop(); childOk = true; childSt = fr.st;
        if (stack.length === 0) return fr.st;
      } else {
        stack.push(newFrame(fr.st, fr.comps[fr.ci], childCtx(fr.ctx)));
      }
    } else if (fr.mode === 'branch') {
      if (childOk) {
        stack.pop(); childSt = childSt;
        if (stack.length === 0) return childSt;
        continue;
      }
      fr.bi++;
      if (fr.bi >= fr.branches.length) {
        stack.pop(); childOk = false; childSt = null;
        if (stack.length === 0) return null;
      } else {
        const cctx = childCtx(fr.ctx);
        if (fr.pick) cctx.resolved.add(fr.pick.li * 64 + fr.pick.j);
        stack.push(newFrame(fr.branches[fr.bi], fr.cells, cctx));
      }
    } else if (fr.mode === 'branchLazy') {
      if (childOk) {
        stack.pop();
        if (stack.length === 0) return childSt;
        continue;
      }
      fr.bi++;
      if (!pushLazyBranch(pz, stack, fr)) {
        stack.pop(); childOk = false; childSt = null;
        if (stack.length === 0) return null;
      }
    }
  }
  return null;
}

// Pushes the next lazy branch child (placement applied + propagated).
// Returns false when no further start propagates consistently.
function pushLazyBranch(pz, stack, fr) {
  while (fr.bi < fr.order.length) {
    if (pz.work > pz.budget) { pz.budgetOut = true; return false; }
    const st2 = { grid: Int8Array.from(fr.st.grid), unknowns: fr.st.unknowns };
    const seeds = [];
    let ok = applyPlacement(pz, st2, fr.pick.li, fr.pick.j, fr.order[fr.bi], seeds);
    if (ok) ok = propagate(pz, st2, seeds);
    if (ok) {
      const cctx = childCtx(fr.ctx);
      cctx.resolved.add(fr.pick.li * 64 + fr.pick.j);
      stack.push(newFrame(st2, fr.cells, cctx));
      return true;
    }
    fr.bi++;
  }
  return false;
}

// Cell probing (depth-1 lookahead) — cheap wins on constrained puzzles.
function probeCells(pz, st, maxProbes) {
  const { W, H } = pz;
  const grid = st.grid;
  const { rowU, colU } = lineUnknowns(pz, grid);
  const cells = [];
  for (let y = 0; y < H; y++) {
    if (rowU[y] === 0) continue;
    const base = y * W;
    for (let x = 0; x < W; x++) if (grid[base + x] === 0) cells.push(base + x);
  }
  cells.sort((a, b) => {
    const ka = rowU[(a / W) | 0] * colU[a % W];
    const kb = rowU[(b / W) | 0] * colU[b % W];
    return ka - kb || a - b;
  });
  let probes = 0, progress = false;
  for (const idx of cells) {
    if (grid[idx] !== 0) continue;
    if (probes >= maxProbes || pz.work > pz.budget) break;
    probes++;
    const y = (idx / W) | 0, x = idx % W;
    let forced = 0;
    for (const v of [1, 2]) {
      const st2 = { grid: Int8Array.from(grid), unknowns: st.unknowns - 1 };
      st2.grid[idx] = v;
      if (!propagate(pz, st2, [y, H + x])) forced = v === 1 ? 2 : 1;
    }
    if (forced !== 0) {
      grid[idx] = forced; st.unknowns--;
      if (!propagate(pz, st, [y, H + x])) return 'contra';
      progress = true;
      if (st.unknowns === 0) return 'solved';
    }
  }
  return st.unknowns === 0 ? 'solved' : progress ? 'progress' : 'stuck';
}

// ---------- belief propagation (for planted random puzzles) ----------
// Weighted forward-backward on the clue automaton gives per-cell posterior
// logits under per-cell prior logits from perpendicular factors.
let accF = new Float64Array(0), accB = new Float64Array(0);
const valsF = [], valsB = [];
function ensureBPScratch(S) {
  if (accF.length < S) { accF = new Float64Array(S); accB = new Float64Array(S); }
  while (valsF.length < 72) { valsF.push(new Float64Array(256)); valsB.push(new Float64Array(256)); }
}

function lineMarginals(line, cells, n, prior, outLogit) {
  const { k, S, slotOf, acceptIds, ids, n1s, n0s } = line;
  ensureScratch(S);
  ensureBPScratch(S);
  if (genF > 1000000) { markF.fill(0); bPar[0].fill(0); bPar[1].fill(0); genF = 0; genB = 0; }
  genF++;
  // forward
  activeF[0].length = 0;
  activeF[0].push(slotOf.get(0));
  valsF[0][0] = 1;
  markF[0] = genF * 1000;
  for (let i = 0; i < n; i++) {
    const cur = activeF[i], nxt = activeF[i + 1];
    nxt.length = 0;
    const cv = cells[i], stamp = genF * 1000 + i + 1;
    const w1 = cv === 1 ? 1 : Math.exp(prior[i]);
    for (let a = 0; a < cur.length; a++) {
      const s = cur[a], av = valsF[i][a];
      if (cv !== 2 && n1s[s] >= 0) {
        const id = n1s[s];
        if (markF[id] !== stamp) { markF[id] = stamp; accF[id] = 0; nxt.push(slotOf.get(id)); }
        accF[id] += av * w1;
      }
      if (cv !== 1 && n0s[s] >= 0) {
        const id = n0s[s];
        if (markF[id] !== stamp) { markF[id] = stamp; accF[id] = 0; nxt.push(slotOf.get(id)); }
        accF[id] += av;
      }
    }
    if (nxt.length === 0) return false;
    let sum = 0;
    for (let a = 0; a < nxt.length; a++) sum += accF[ids[nxt[a]]];
    if (!(sum > 0)) return false;
    for (let a = 0; a < nxt.length; a++) valsF[i + 1][a] = accF[ids[nxt[a]]] / sum;
  }
  // backward + marginals; accB holds beta[i+1] by state id
  accB.fill(0);
  let anyAccept = false;
  for (const id of acceptIds) {
    if (markF[id] === genF * 1000 + n) { accB[id] = 1; anyAccept = true; }
  }
  if (!anyAccept) return false;
  for (let i = n - 1; i >= 0; i--) {
    const cv = cells[i];
    const w1 = cv === 1 ? 1 : Math.exp(prior[i]);
    const cur = activeF[i];
    let num1 = 0, num0 = 0;
    for (let a = 0; a < cur.length; a++) {
      const s = cur[a], av = valsF[i][a];
      if (cv !== 2 && n1s[s] >= 0) num1 += av * w1 * accB[n1s[s]];
      if (cv !== 1 && n0s[s] >= 0) num0 += av * accB[n0s[s]];
    }
    if (cv === 1) outLogit[i] = 25;
    else if (cv === 2) outLogit[i] = -25;
    else {
      if (!(num1 + num0 > 0)) return false;
      outLogit[i] = Math.log((num1 + 1e-300) / (num0 + 1e-300));
    }
    // beta[i] over cur slots, then refill accB
    let sum = 0;
    for (let a = 0; a < cur.length; a++) {
      const s = cur[a];
      let bv = 0;
      if (cv !== 2 && n1s[s] >= 0) bv += w1 * accB[n1s[s]];
      if (cv !== 1 && n0s[s] >= 0) bv += accB[n0s[s]];
      valsB[i][a] = bv;
      sum += bv;
    }
    if (!(sum > 0)) return false;
    accB.fill(0);
    for (let a = 0; a < cur.length; a++) accB[ids[cur[a]]] = valsB[i][a] / sum;
  }
  return true;
}

const clampLogit = (v) => (v > 25 ? 25 : v < -25 ? -25 : v);

// Runs damped BP; LR/LC hold factor->cell logits, updated in place.
// Returns belief logits per cell, or null on contradiction.
function runBP(pz, st, LR, LC, maxRounds) {
  const { W, H, lines } = pz;
  const grid = st.grid;
  const prior = new Float64Array(Math.max(W, H));
  const post = new Float64Array(Math.max(W, H));
  const cells = new Int8Array(Math.max(W, H));
  const damp = pz.bpDamp;
  for (let round = 0; round < maxRounds; round++) {
    if (pz.work > pz.budget) { pz.budgetOut = true; return null; }
    let maxDelta = 0;
    for (let y = 0; y < H; y++) {
      const base = y * W;
      for (let x = 0; x < W; x++) { cells[x] = grid[base + x]; prior[x] = LC[base + x]; }
      pz.work += 12;
      if (!lineMarginals(lines[y], cells, W, prior, post)) return null;
      for (let x = 0; x < W; x++) {
        const idx = base + x;
        if (grid[idx] !== 0) continue;
        const nv = clampLogit(post[x] - prior[x]);
        const dv = nv - LR[idx];
        LR[idx] += (1 - damp) * dv;
        if (Math.abs(dv) > maxDelta) maxDelta = Math.abs(dv);
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) { const idx = y * W + x; cells[y] = grid[idx]; prior[y] = LR[idx]; }
      pz.work += 12;
      if (!lineMarginals(lines[H + x], cells, H, prior, post)) return null;
      for (let y = 0; y < H; y++) {
        const idx = y * W + x;
        if (grid[idx] !== 0) continue;
        const nv = clampLogit(post[y] - prior[y]);
        const dv = nv - LC[idx];
        LC[idx] += (1 - damp) * dv;
        if (Math.abs(dv) > maxDelta) maxDelta = Math.abs(dv);
      }
    }
    if (maxDelta < 0.02) break;
  }
  const beliefs = new Float64Array(W * H);
  for (let i = 0; i < beliefs.length; i++) beliefs[i] = LR[i] + LC[i];
  return beliefs;
}


// Finisher for small residual subproblems: cell branching with
// contradiction probing at every node. Returns a solved state, 'contra'
// when the subtree is exhausted (prune), or null when inconclusive
// (node/work cap hit; caller falls back to normal BP branching).
function finishSmall(pz, rootSt, beliefs, workCap) {
  const { W, H } = pz;
  const capEnd = Math.min(pz.budget, pz.work + workCap);
  const stack = [{ st: { grid: Int8Array.from(rootSt.grid), unknowns: rootSt.unknowns }, stage: 0, idx: -1, v1: 1 }];
  let nodes = 0;
  while (stack.length > 0) {
    if (pz.work > pz.budget) { pz.budgetOut = true; return null; }
    if (pz.work > capEnd || nodes > 600) return null;
    const fr = stack[stack.length - 1];
    if (fr.stage === 0) {
      nodes++;
      const pr = probeCells(pz, fr.st, 300);
      if (pr === 'contra') { stack.pop(); continue; }
      if (fr.st.unknowns === 0) return fr.st;
      const { rowU, colU } = lineUnknowns(pz, fr.st.grid);
      let best = -1, bestKey = Infinity;
      for (let i = 0; i < fr.st.grid.length; i++) {
        if (fr.st.grid[i] !== 0) continue;
        const k = rowU[(i / W) | 0] * colU[i % W];
        if (k < bestKey) { bestKey = k; best = i; }
      }
      fr.idx = best;
      fr.v1 = beliefs && beliefs[best] < 0 ? 2 : 1;
      fr.stage = 1;
      const st2 = { grid: Int8Array.from(fr.st.grid), unknowns: fr.st.unknowns - 1 };
      st2.grid[best] = fr.v1;
      if (propagate(pz, st2, [((best / W) | 0), H + (best % W)])) stack.push({ st: st2, stage: 0, idx: -1, v1: 1 });
    } else if (fr.stage === 1) {
      fr.stage = 2;
      const st2 = { grid: Int8Array.from(fr.st.grid), unknowns: fr.st.unknowns - 1 };
      st2.grid[fr.idx] = fr.v1 === 1 ? 2 : 1;
      if (propagate(pz, st2, [((fr.idx / W) | 0), H + (fr.idx % W)])) stack.push({ st: st2, stage: 0, idx: -1, v1: 1 });
    } else {
      stack.pop();
    }
  }
  return 'contra';
}

// BP-guided decimation search with complete backtracking over confident
// batches: branch f fixes batch[0..f-1] to their BP values and flips
// batch[f]; f == batch.length fixes the whole batch (tried first).
function bpSearch(pz, rootSt) {
  const { W, H } = pz;
  const mkFrame = (st, LR, LC) => ({ st, LR, LC, batch: null, order: null, bi: 0 });
  const LR0 = new Float64Array(W * H), LC0 = new Float64Array(W * H);
  if (pz.bpNoise > 0) {
    for (let i = 0; i < LR0.length; i++) { LR0[i] = (rngNext(pz) - 0.5) * pz.bpNoise; LC0[i] = (rngNext(pz) - 0.5) * pz.bpNoise; }
  }
  const stack = [mkFrame(rootSt, LR0, LC0)];
  let childOk = false, childSt = null;
  while (stack.length > 0) {
    if (pz.work > pz.budget) { pz.budgetOut = true; return null; }
    const fr = stack[stack.length - 1];
    if (fr.batch === null) {
      if (fr.st.unknowns === 0) {
        stack.pop(); childOk = true; childSt = fr.st;
        if (stack.length === 0) return fr.st;
        continue;
      }
      const depth0 = stack.length - 1;
      if (fr.st.unknowns <= 500) {
        const fin = finishSmall(pz, fr.st, null, 120000);
        if (fin === 'contra') {
          stack.pop(); childOk = false; childSt = null;
          if (stack.length === 0) return null;
          continue;
        }
        if (fin) {
          stack.pop(); childOk = true; childSt = fin;
          if (stack.length === 0) return fin;
          continue;
        }
        if (pz.work > pz.budget) { pz.budgetOut = true; return null; }
      }
      const beliefs = runBP(pz, fr.st, fr.LR, fr.LC, depth0 === 0 ? pz.bpRounds : 12);
      if (beliefs === null) {
        stack.pop(); childOk = false; childSt = null;
        if (stack.length === 0) return null;
        continue;
      }
      // Contradiction probing on the most uncertain cells (shallow nodes
      // only): forces cells BP cannot decide and prunes wrong subtrees
      // before batch branching commits to them.
      const depth = stack.length - 1;
      if (depth <= 8 && fr.st.unknowns > 0) {
        const pr = probeCells(pz, fr.st, depth === 0 ? 300 : 120);
        if (pr === 'contra') {
          stack.pop(); childOk = false; childSt = null;
          if (stack.length === 0) return null;
          continue;
        }
        if (pr === 'solved' || fr.st.unknowns === 0) {
          stack.pop(); childOk = true; childSt = fr.st;
          if (stack.length === 0) return fr.st;
          continue;
        }
        if (pz.work > pz.budget) { pz.budgetOut = true; return null; }
      }
      const conf = [];
      let bestIdx = -1, bestAbs = -1;
      for (let i = 0; i < beliefs.length; i++) {
        if (fr.st.grid[i] !== 0) continue;
        const ab = Math.abs(beliefs[i]);
        if (ab > bestAbs) { bestAbs = ab; bestIdx = i; }
        if (ab >= pz.bpT) conf.push({ idx: i, val: beliefs[i] > 0 ? 1 : 2, ab });
      }
      conf.sort((a, b) => b.ab - a.ab);
      // Adaptive batch: large when BP is broadly confident (easy region),
      // small near the phase transition so a wrong fix is recovered by a
      // shallow flip instead of a deep subtree. Batch is most-confident
      // first; flip branches try the least confident of the batch first.
      const K = conf.length > 400 ? 120 : conf.length > 120 ? 40 : Math.min(12, conf.length);
      fr.batch = conf.length > 0 ? conf.slice(0, K) : [{ idx: bestIdx, val: beliefs[bestIdx] > 0 ? 1 : 2, ab: bestAbs }];
      fr.order = [fr.batch.length];
      for (let f = fr.batch.length - 1; f >= 0; f--) fr.order.push(f);
      fr.bi = 0;
      if (!pushBPChild(pz, stack, fr)) {
        stack.pop(); childOk = false; childSt = null;
        if (stack.length === 0) return null;
      }
    } else {
      if (childOk) {
        stack.pop();
        if (stack.length === 0) return childSt;
        continue;
      }
      fr.bi++;
      if (!pushBPChild(pz, stack, fr)) {
        stack.pop(); childOk = false; childSt = null;
        if (stack.length === 0) return null;
      }
    }
  }
  return null;
}

function pushBPChild(pz, stack, fr) {
  const { W, H } = pz;
  while (fr.bi < fr.order.length) {
    if (pz.work > pz.budget) { pz.budgetOut = true; return false; }
    const f = fr.order[fr.bi];
    const st2 = { grid: Int8Array.from(fr.st.grid), unknowns: fr.st.unknowns };
    const seeds = [];
    let ok = true;
    for (let k = 0; k < f && k < fr.batch.length; k++) {
      if (!setCell(pz, st2, fr.batch[k].idx, fr.batch[k].val, seeds)) { ok = false; break; }
    }
    if (ok && f < fr.batch.length) {
      const b = fr.batch[f];
      if (!setCell(pz, st2, b.idx, b.val === 1 ? 2 : 1, seeds)) ok = false;
    }
    if (ok) ok = propagate(pz, st2, seeds);
    if (ok && st2.unknowns > 0 && st2.unknowns <= 500) {
      const fin = finishSmall(pz, st2, null, 80000);
      if (fin === 'contra') ok = false;
      else if (fin) {
        stack.push({ st: fin, LR: Float64Array.from(fr.LR), LC: Float64Array.from(fr.LC), batch: null, order: null, bi: 0 });
        return true;
      }
      if (pz.work > pz.budget) { pz.budgetOut = true; return false; }
    }
    if (ok && pz.bpProbeCells && st2.unknowns > 0) {
      const pr = probeCells(pz, st2, 150);
      if (pr === 'contra') ok = false;
    }
    if (ok) {
      stack.push({
        st: st2,
        LR: Float64Array.from(fr.LR),
        LC: Float64Array.from(fr.LC),
        batch: null, order: null, bi: 0,
      });
      return true;
    }
    fr.bi++;
  }
  return false;
}

// ---------- min-conflicts repair ----------
// Line cost: minimum cell flips to make the line's runs match its clue
// (locked cells cannot flip). DP over the clue automaton.
function lineCost(line, cells, n, locked) {
  const { S, slotOf, acceptIds, ids, n1s, n0s } = line;
  ensureScratch(S);
  if (genF > 1000000) { markF.fill(0); bPar[0].fill(0); bPar[1].fill(0); genF = 0; genB = 0; }
  genF++;
  activeF[0].length = 0;
  activeF[0].push(slotOf.get(0));
  valsF[0][0] = 0;
  markF[0] = genF * 1000;
  const INF = 1e9;
  for (let i = 0; i < n; i++) {
    const cur = activeF[i], nxt = activeF[i + 1];
    nxt.length = 0;
    const cv = cells[i], lk = locked[i], stamp = genF * 1000 + i + 1;
    for (let a = 0; a < cur.length; a++) {
      const s = cur[a], av = valsF[i][a];
      if (n1s[s] >= 0 && !(lk && cv === 2)) {
        const id = n1s[s], c = av + (cv === 1 ? 0 : 1);
        if (markF[id] !== stamp) { markF[id] = stamp; accF[id] = c; nxt.push(slotOf.get(id)); }
        else if (c < accF[id]) accF[id] = c;
      }
      if (n0s[s] >= 0 && !(lk && cv === 1)) {
        const id = n0s[s], c = av + (cv === 2 ? 0 : 1);
        if (markF[id] !== stamp) { markF[id] = stamp; accF[id] = c; nxt.push(slotOf.get(id)); }
        else if (c < accF[id]) accF[id] = c;
      }
    }
    if (nxt.length === 0) return INF;
    for (let a = 0; a < nxt.length; a++) valsF[i + 1][a] = accF[ids[nxt[a]]];
  }
  let best = INF;
  for (const id of acceptIds) {
    if (markF[id] === genF * 1000 + n && accF[id] < best) best = accF[id];
  }
  return best;
}

// Local repair from a BP-rounded grid: repeatedly flip the cell in a
// violated line that most reduces total line cost (min-conflicts with
// random walk and restarts). Deterministic via the seeded PRNG.
function repairSearch(pz, baseSt) {
  const { W, H, lines } = pz;
  const LR = new Float64Array(W * H), LC = new Float64Array(W * H);
  if (pz.bpNoise > 0) {
    for (let i = 0; i < LR.length; i++) { LR[i] = (rngNext(pz) - 0.5) * pz.bpNoise; LC[i] = (rngNext(pz) - 0.5) * pz.bpNoise; }
  }
  const beliefs = runBP(pz, baseSt, LR, LC, 40);
  if (beliefs === null) return null;
  const locked = new Uint8Array(W * H);
  for (let i = 0; i < locked.length; i++) locked[i] = baseSt.grid[i] !== 0 ? 1 : 0;
  const cells = new Int8Array(Math.max(W, H));
  const lockLine = new Uint8Array(Math.max(W, H));
  const costOf = (grid, li) => {
    pz.work += 8;
    if (li < H) {
      const base = li * W;
      for (let x = 0; x < W; x++) { cells[x] = grid[base + x]; lockLine[x] = locked[base + x]; }
      return lineCost(lines[li], cells, W, lockLine);
    }
    const c = li - H;
    for (let y = 0; y < H; y++) { const idx = y * W + c; cells[y] = grid[idx]; lockLine[y] = locked[idx]; }
    return lineCost(lines[li], cells, H, lockLine);
  };
  for (let restart = 0; pz.work <= pz.budget; restart++) {
    const grid = Int8Array.from(baseSt.grid);
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === 0) grid[i] = beliefs[i] > 0 ? 1 : 2;
    }
    if (restart > 0) {
      for (let i = 0; i < grid.length; i++) {
        if (!locked[i] && rngNext(pz) < 0.04) grid[i] = grid[i] === 1 ? 2 : 1;
      }
    }
    const costs = new Int32Array(H + W);
    let total = 0;
    for (let li = 0; li < H + W; li++) { costs[li] = costOf(grid, li); total += costs[li]; }
    let steps = 0, sinceImprove = 0, bestTotal = total;
    while (total > 0 && pz.work <= pz.budget) {
      steps++;
      // pick a violated line (random among violated)
      let li = -1, seen = 0;
      for (let l = 0; l < H + W; l++) {
        if (costs[l] > 0) { seen++; if (rngNext(pz) < 1 / seen) li = l; }
      }
      if (li < 0) break;
      const n = li < H ? W : H;
      const idxOf = (p) => (li < H ? li * W + p : p * W + (li - H));
      const perpOf = (p) => (li < H ? H + p : p);
      let bestP = -1, bestDelta = Infinity;
      const walk = rngNext(pz) < 0.08;
      for (let p = 0; p < n; p++) {
        const idx = idxOf(p);
        if (locked[idx]) continue;
        const old = grid[idx];
        grid[idx] = old === 1 ? 2 : 1;
        const delta = costOf(grid, li) + costOf(grid, perpOf(p)) - costs[li] - costs[perpOf(p)];
        grid[idx] = old;
        if (walk) { if (bestP < 0 || rngNext(pz) < 0.3) { bestP = p; bestDelta = delta; } }
        else if (delta < bestDelta || (delta === bestDelta && rngNext(pz) < 0.3)) { bestDelta = delta; bestP = p; }
      }
      if (bestP < 0) break;
      const idx = idxOf(bestP);
      grid[idx] = grid[idx] === 1 ? 2 : 1;
      const pl = perpOf(bestP);
      total += bestDelta;
      costs[li] = costOf(grid, li);
      costs[pl] = costOf(grid, pl);
      if (total < bestTotal) { bestTotal = total; sinceImprove = 0; } else sinceImprove++;
      if (sinceImprove > 2500) break;
    }
    if (total === 0) {
      const st = { grid, unknowns: 0 };
      if (verify(pz, grid)) return st;
    }
    if (pz.work > pz.budget) { pz.budgetOut = true; break; }
  }
  return null;
}

function luby(i) {
  let k = 1;
  while ((1 << k) - 1 < i) k++;
  if (i === (1 << k) - 1) return 1 << (k - 1);
  return luby(i - (1 << (k - 1)) + 1);
}

function solvePuzzle(pz, searchBudget) {
  const base = { grid: new Int8Array(pz.W * pz.H), unknowns: pz.W * pz.H };
  if (!propagate(pz, base, null)) return base;
  pz.budget = pz.work + Math.floor(searchBudget * 0.14);
  let r = 'progress';
  while (r === 'progress' && base.unknowns > 0 && pz.work <= pz.budget) {
    r = probeCells(pz, base, 400);
    if (r === 'contra') return base;
  }
  if (base.unknowns === 0) return base;
  const budgetEnd = pz.work + searchBudget;
  // Phase B: BP-guided decimation search.
  pz.budget = pz.work + Math.floor(searchBudget * 0.72);
  pz.budgetOut = false;
  const bpSolved = bpSearch(pz, { grid: Int8Array.from(base.grid), unknowns: base.unknowns });
  if (DEBUG) console.error(`  phaseB bp solved=${!!bpSolved} work=${pz.work}`);
  if (bpSolved) return bpSolved;
  // Phase B2: min-conflicts repair from a BP rounding.
  pz.budget = Math.min(budgetEnd, pz.work + Math.floor(searchBudget * 0.05));
  pz.budgetOut = false;
  const repaired = repairSearch(pz, { grid: Int8Array.from(base.grid), unknowns: base.unknowns });
  if (DEBUG) console.error(`  phaseB2 repair solved=${!!repaired} work=${pz.work} budgetOut=${pz.budgetOut}`);
  if (repaired) return repaired;
  // Phase C: placement DFS with restarts on the remaining budget.
  pz.budget = budgetEnd;
  pz.budgetOut = false;
  const open = [];
  for (let i = 0; i < base.grid.length; i++) if (base.grid[i] === 0) open.push(i);
  let best = base;
  const baseSeed = (pz.W * 1000003 + pz.H * 9176 + open.length * 131 + (pz.seedSalt || 0)) >>> 0;
  for (let attempt = 0; pz.work <= pz.budget; attempt++) {
    pz.rngState = (baseSeed + attempt * 2654435761) >>> 0;
    pz.noise = attempt === 0 ? 0 : Math.min(1.2, 0.15 * attempt);
    pz.nodeBase = pz.nodes;
    pz.nodeLimit = 250 * luby(attempt + 1);
    pz.restart = false;
    pz.restarts = attempt;
    const st = { grid: Int8Array.from(base.grid), unknowns: base.unknowns };
    const solved = search(pz, st, open);
    if (DEBUG) console.error(`  phaseC attempt=${attempt} solved=${!!solved} work=${pz.work} restart=${pz.restart} budgetOut=${pz.budgetOut} nodes=${pz.nodes}`);
    if (solved) return solved;
    if (st.unknowns < best.unknowns) best = { grid: Int8Array.from(st.grid), unknowns: st.unknowns };
    if (!pz.restart && !pz.budgetOut) break; // exhausted search space (no solution found)
    if (pz.budgetOut) break;
  }
  return best;
}

function verify(pz, grid) {
  const { W, H, rowClues, colClues } = pz;
  const clueOf = (get, n) => {
    const out = []; let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === 1) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const eq = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!eq(clueOf((x) => grid[y * W + x], W), rowClues[y])) return false;
  for (let x = 0; x < W; x++) if (!eq(clueOf((y) => grid[y * W + x], H), colClues[x])) return false;
  return true;
}

// ---------- driver ----------
function parseClue(s) {
  const t = s.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => {
  const text = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const lines = text.split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const rowClues = [], colClues = [];
  for (let r = 0; r < H; r++) rowClues.push(parseClue(lines[1 + r] ?? '0'));
  for (let c = 0; c < W; c++) colClues.push(parseClue(lines[1 + H + c] ?? '0'));
  return { id, pz: makePuzzle(W, H, rowClues, colClues) };
});

// Global work budget across the set. Puzzles are solved largest-first with
// budget rollover: each gets a front-loaded share of what remains, and
// whatever it does not use rolls to the next. Unsolved puzzles then get a
// second pass with the leftover and noise-perturbed BP restarts.
const TOTAL_BUDGET = 3800000;
const totalArea = puzzles.reduce((a, p) => a + p.pz.W * p.pz.H, 0);
const results = new Map();
let totalWork = 0;
{
  let remaining = TOTAL_BUDGET, remArea = totalArea;
  const order = [...puzzles].sort((a, b) => b.pz.W * b.pz.H - a.pz.W * a.pz.H);
  for (const { id, pz } of order) {
    const area = pz.W * pz.H;
    const share = Math.min(remaining, Math.floor((remaining * area * 1.3) / remArea) + 8000);
    const before = pz.work;
    const st = solvePuzzle(pz, share);
    remaining -= pz.work - before;
    remArea -= area;
    results.set(id, st);
  }
  totalWork = TOTAL_BUDGET - remaining;
  const unsolved = order.filter(({ id }) => results.get(id).unknowns > 0);
  if (unsolved.length > 0 && remaining > 20000) {
    let remArea2 = unsolved.reduce((a, p) => a + p.pz.W * p.pz.H, 0);
    for (const { id, pz } of unsolved) {
      const area = pz.W * pz.H;
      pz.rngState = (pz.W * 7919 + pz.H * 104729 + 55555) >>> 0;
      pz.bpNoise = 1.5;
      pz.bpDamp = 0.5;
      pz.seedSalt = 987654321;
      const share = Math.min(remaining, Math.floor((remaining * area * 1.3) / remArea2) + 8000);
      const before = pz.work;
      const st = solvePuzzle(pz, share);
      remaining -= pz.work - before;
      remArea2 -= area;
      if (st.unknowns < results.get(id).unknowns) results.set(id, st);
    }
    totalWork = TOTAL_BUDGET - remaining;
  }
}
for (const { id, pz } of puzzles) {
  const st = results.get(id);
  const rows = [];
  for (let y = 0; y < pz.H; y++) {
    let row = '';
    for (let x = 0; x < pz.W; x++) row += st.grid[y * pz.W + x] === 1 ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
  if (DEBUG) {
    console.error(`${id} ${pz.W}x${pz.H} solved=${st.unknowns === 0 && verify(pz, st.grid)} unknowns=${st.unknowns} work=${pz.work} hits=${pz.hits} misses=${pz.misses} nodes=${pz.nodes} probes=${pz.probes} probeGain=${pz.probeGain || 0} props=${pz.props} restarts=${pz.restarts} budgetOut=${pz.budgetOut}`);
  }
}
if (DEBUG) console.error(`total work=${totalWork}`);
