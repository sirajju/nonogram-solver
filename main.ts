// Nonogram solver — make.fun bounty nonogram-solver-01-run-20261202.
// Reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt (one line per row, '#' filled, '.' empty).
// Complete line-propagation + probing + look-ahead DFS. Fully deterministic: no clock, no randomness, no
// network. A per-puzzle work budget (counted in line-solve operations, not wall time) guarantees the whole
// set finishes well inside the sandbox's wall budget while staying byte-identical across the two graded runs.
// Local run on the practice set:
//   mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1, EMPTY = 0, FILLED = 1;
// Max line-solve operations spent per puzzle before giving up and emitting a well-formed (blank) grid.
const OP_BUDGET = 150000;

function makeSolver(width: number, height: number, rowClues: number[][], colClues: number[][]) {
  const H = height, Wd = width, nLines = H + Wd;
  const g = new Int8Array(Wd * H).fill(UNKNOWN);
  const undo = new Int32Array(Wd * H + 16); let undoLen = 0;
  const maxN = Math.max(Wd, H);
  const lineCells = new Int8Array(maxN);
  const outBuf = new Int8Array(maxN);
  let ops = 0, solved = false;

  // Per-line solver: forces every cell with a single value across all placements of `clue` consistent with
  // `cells` (length n). Returns outBuf (forced states) or null on contradiction.
  function solveLine(cells: Int8Array, clue: number[], n: number): Int8Array | null {
    ops++;
    const m = clue.length, W = m + 1;
    const idx = (i: number, j: number): number => i * W + j;
    const feas = new Uint8Array((n + 1) * W);
    for (let i = n; i >= 0; i--) for (let j = m; j >= 0; j--) {
      if (j === m) { feas[idx(i, j)] = (i === n) ? 1 : (cells[i] !== FILLED && feas[idx(i + 1, m)]) ? 1 : 0; continue; }
      let ok = 0;
      if (cells[i] !== FILLED && feas[idx(i + 1, j)]) ok = 1;
      if (!ok) { const L = clue[j]; if (i + L <= n) { let can = 1; for (let k = i; k < i + L; k++) if (cells[k] === EMPTY) { can = 0; break; } if (can) { if (i + L === n) { if (j + 1 === m) ok = 1; } else if (cells[i + L] !== FILLED && feas[idx(i + L + 1, j + 1)]) ok = 1; } } }
      feas[idx(i, j)] = ok;
    }
    if (!feas[idx(0, 0)]) return null;
    const pF = new Uint8Array(n), pE = new Uint8Array(n);
    const seen = new Uint8Array((n + 1) * W);
    const st: number[] = [0]; seen[0] = 1;
    while (st.length) {
      const s = st.pop()!; const i = (s / W) | 0, j = s % W;
      if (i === n) continue;
      if (j < m) {
        if (cells[i] !== FILLED && feas[idx(i + 1, j)]) { pE[i] = 1; const ns = idx(i + 1, j); if (!seen[ns]) { seen[ns] = 1; st.push(ns); } }
        const L = clue[j];
        if (i + L <= n) { let can = 1; for (let k = i; k < i + L; k++) if (cells[k] === EMPTY) { can = 0; break; }
          if (can) { if (i + L === n) { if (j + 1 === m) { for (let k = i; k < i + L; k++) pF[k] = 1; const ns = idx(i + L, j + 1); if (!seen[ns]) { seen[ns] = 1; st.push(ns); } } }
            else if (cells[i + L] !== FILLED && feas[idx(i + L + 1, j + 1)]) { for (let k = i; k < i + L; k++) pF[k] = 1; pE[i + L] = 1; const ns = idx(i + L + 1, j + 1); if (!seen[ns]) { seen[ns] = 1; st.push(ns); } } } }
      } else { if (cells[i] !== FILLED) { pE[i] = 1; const ns = idx(i + 1, m); if (!seen[ns]) { seen[ns] = 1; st.push(ns); } } }
    }
    for (let k = 0; k < n; k++) { const f = pF[k], e = pE[k]; outBuf[k] = (f && e) ? UNKNOWN : f ? FILLED : e ? EMPTY : 2; if (outBuf[k] === 2) return null; }
    return outBuf;
  }

  const qArr = new Int32Array(nLines * 4 + 16); const inqV = new Int32Array(nLines); let qv = 0;
  const setCell = (p: number, v: number): void => { g[p] = v; undo[undoLen++] = p; };
  const revertTo = (mark: number): void => { while (undoLen > mark) g[undo[--undoLen]] = UNKNOWN; };

  function propagate(seedA: number, seedB: number): boolean {
    qv++; let qh = 0, qt = 0;
    qArr[qt++] = seedA; inqV[seedA] = qv;
    if (seedB >= 0 && seedB !== seedA) { qArr[qt++] = seedB; inqV[seedB] = qv; }
    while (qh < qt) {
      const line = qArr[qh++]; inqV[line] = qv - 1;
      if (line < H) {
        const r = line, base = r * Wd;
        for (let c = 0; c < Wd; c++) lineCells[c] = g[base + c];
        const res = solveLine(lineCells, rowClues[r], Wd); if (!res) return false;
        for (let c = 0; c < Wd; c++) if (res[c] !== UNKNOWN && g[base + c] === UNKNOWN) { setCell(base + c, res[c]); const cl = H + c; if (inqV[cl] !== qv) { inqV[cl] = qv; qArr[qt++] = cl; } }
      } else {
        const c = line - H;
        for (let r = 0; r < H; r++) lineCells[r] = g[r * Wd + c];
        const res = solveLine(lineCells, colClues[c], H); if (!res) return false;
        for (let r = 0; r < H; r++) if (res[r] !== UNKNOWN && g[r * Wd + c] === UNKNOWN) { setCell(r * Wd + c, res[r]); if (inqV[r] !== qv) { inqV[r] = qv; qArr[qt++] = r; } }
      }
      if (qt > qArr.length - 4) { let w = 0; for (let k = qh; k < qt; k++) qArr[w++] = qArr[k]; qt = w; qh = 0; }
    }
    return true;
  }

  function probe(): boolean {
    let changed = true;
    while (changed) {
      changed = false;
      for (let p = 0; p < g.length; p++) {
        if (g[p] !== UNKNOWN) continue;
        if (ops > OP_BUDGET) return true;
        const r = (p / Wd) | 0, c = p - r * Wd;
        const frontier = (c > 0 && g[p - 1] !== UNKNOWN) || (c < Wd - 1 && g[p + 1] !== UNKNOWN) || (r > 0 && g[p - Wd] !== UNKNOWN) || (r < H - 1 && g[p + Wd] !== UNKNOWN);
        if (!frontier) continue;
        let mark = undoLen; setCell(p, FILLED); const okF = propagate(r, H + c); revertTo(mark);
        if (!okF) { mark = undoLen; setCell(p, EMPTY); if (!propagate(r, H + c)) return false; changed = true; continue; }
        mark = undoLen; setCell(p, EMPTY); const okE = propagate(r, H + c); revertTo(mark);
        if (!okE) { mark = undoLen; setCell(p, FILLED); if (!propagate(r, H + c)) return false; changed = true; continue; }
      }
    }
    return true;
  }

  // Look-ahead branch: among frontier unknowns, choose the cell+first-value that forces the most propagation.
  function chooseBranch(): { solved?: boolean; contradiction?: boolean; force?: number; val?: number; cell?: number; first?: number } {
    let anyUnknown = false;
    for (let p = 0; p < g.length; p++) if (g[p] === UNKNOWN) { anyUnknown = true; break; }
    if (!anyUnknown) return { solved: true };
    let bestP = -1, bestScore = -1, bestFirst = FILLED, found = 0;
    const CAP = 48;
    for (let p = 0; p < g.length && found < CAP; p++) {
      if (g[p] !== UNKNOWN) continue;
      const r = (p / Wd) | 0, c = p - r * Wd;
      const frontier = (c > 0 && g[p - 1] !== UNKNOWN) || (c < Wd - 1 && g[p + 1] !== UNKNOWN) || (r > 0 && g[p - Wd] !== UNKNOWN) || (r < H - 1 && g[p + Wd] !== UNKNOWN);
      if (!frontier) continue;
      found++;
      let mark = undoLen; setCell(p, FILLED); const okF = propagate(r, H + c); const detF = okF ? (undoLen - mark) : -1; revertTo(mark);
      mark = undoLen; setCell(p, EMPTY); const okE = propagate(r, H + c); const detE = okE ? (undoLen - mark) : -1; revertTo(mark);
      if (!okF && !okE) return { contradiction: true };
      if (!okF) return { force: p, val: EMPTY };
      if (!okE) return { force: p, val: FILLED };
      const score = Math.min(detF, detE);
      if (score > bestScore) { bestScore = score; bestP = p; bestFirst = detF >= detE ? FILLED : EMPTY; }
    }
    if (bestP < 0) { for (let p = 0; p < g.length; p++) if (g[p] === UNKNOWN) { bestP = p; break; } bestFirst = FILLED; }
    return { cell: bestP, first: bestFirst };
  }

  function search(): boolean {
    if (ops > OP_BUDGET) return false;
    if (!probe()) return false;
    if (ops > OP_BUDGET) return false;
    const b = chooseBranch();
    if (b.solved) return true;
    if (b.contradiction) return false;
    if (b.force !== undefined) {
      const mark = undoLen; setCell(b.force, b.val!);
      const r = (b.force / Wd) | 0, c = b.force - r * Wd;
      if (propagate(r, H + c)) { if (search()) return true; }
      revertTo(mark); return false;
    }
    const p = b.cell!, r = (p / Wd) | 0, c = p - r * Wd;
    const order = b.first === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      const mark = undoLen; setCell(p, v);
      if (propagate(r, H + c)) { if (search()) return true; }
      revertTo(mark);
      if (ops > OP_BUDGET) return false;
    }
    return false;
  }

  function run(): Int8Array | null {
    qv++; let qh = 0, qt = 0;
    for (let l = 0; l < nLines; l++) { qArr[qt++] = l; inqV[l] = qv; }
    while (qh < qt) {
      const line = qArr[qh++]; inqV[line] = qv - 1;
      if (line < H) { const r = line, base = r * Wd; for (let c = 0; c < Wd; c++) lineCells[c] = g[base + c]; const res = solveLine(lineCells, rowClues[r], Wd); if (!res) return null; for (let c = 0; c < Wd; c++) if (res[c] !== UNKNOWN && g[base + c] === UNKNOWN) { setCell(base + c, res[c]); const cl = H + c; if (inqV[cl] !== qv) { inqV[cl] = qv; qArr[qt++] = cl; } } }
      else { const c = line - H; for (let r = 0; r < H; r++) lineCells[r] = g[r * Wd + c]; const res = solveLine(lineCells, colClues[c], H); if (!res) return null; for (let r = 0; r < H; r++) if (res[r] !== UNKNOWN && g[r * Wd + c] === UNKNOWN) { setCell(r * Wd + c, res[r]); if (inqV[r] !== qv) { inqV[r] = qv; qArr[qt++] = r; } } }
      if (qt > qArr.length - 4) { let w = 0; for (let k = qh; k < qt; k++) qArr[w++] = qArr[k]; qt = w; qh = 0; }
    }
    solved = search();
    return solved ? g : null;
  }
  return { run };
}

function parse(s: string): number[] {
  const t = s.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const raw = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
  const [width, height] = raw[0].split(' ').map(Number);
  const rowClues: number[][] = [];
  for (let r = 0; r < height; r++) rowClues.push(parse(raw[1 + r]));
  const colClues: number[][] = [];
  for (let c = 0; c < width; c++) colClues.push(parse(raw[1 + height + c]));

  const grid = makeSolver(width, height, rowClues, colClues).run();
  mkdirSync(join(O, id), { recursive: true });
  const lines: string[] = [];
  for (let r = 0; r < height; r++) {
    let row = '';
    for (let c = 0; c < width; c++) row += grid && grid[r * width + c] === FILLED ? '#' : '.';
    lines.push(row);
  }
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
