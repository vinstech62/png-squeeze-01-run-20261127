// png-squeeze: a lossless PNG compressor for 1280x720 RGBA screenshots.
// One program answers a set of 8 instances in a single run (Node 22, built-ins
// only). Pipeline per instance: decode the stored PNG -> analyse the pixels ->
// try the lossless forms (palette by count / by luminance, grey, RGB, RGBA,
// single transparent-key via tRNS) -> per-row adaptive PNG filtering (fixed,
// minimum-sum, fewest-distinct-pairs, brute-force weighed by zlib) -> the
// smallest form+filter winner is written with an optimal-parsing DEFLATE
// (hash-chain match search + shortest-path parse under a Huffman cost model,
// length-limited Huffman via package-merge, row-aligned block splitting).
// Deterministic: no clock, no environment, no randomness; the same input
// always yields the same bytes.
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- CRC32
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  out[4] = type.charCodeAt(0); out[5] = type.charCodeAt(1);
  out[6] = type.charCodeAt(2); out[7] = type.charCodeAt(3);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out.subarray(4, 8 + data.length)));
  return out;
}
function pngOf(chunks) {
  const sig = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
  let len = sig.length;
  for (const c of chunks) len += c.length;
  const out = new Uint8Array(len);
  out.set(sig, 0);
  let at = sig.length;
  for (const c of chunks) { out.set(c, at); at += c.length; }
  return out;
}
function ihdrOf(w, h, ct) {
  const d = new Uint8Array(13);
  const dv = new DataView(d.buffer);
  dv.setUint32(0, w); dv.setUint32(4, h);
  d[8] = 8; d[9] = ct; d[10] = 0; d[11] = 0; d[12] = 0;
  return d;
}

// ---------------------------------------------------------------- PNG decode
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
function decodePng(bytes) {
  // Minimal reader: IHDR, PLTE, tRNS, IDAT; bit depth 8, non-interlaced.
  let pos = 8;
  let w = 0, h = 0, ct = 6;
  let plte = null, trns = null;
  const idat = [];
  while (pos + 8 <= bytes.length) {
    const len = (bytes[pos] << 24) | (bytes[pos + 1] << 16) | (bytes[pos + 2] << 8) | bytes[pos + 3];
    const type = String.fromCharCode(bytes[pos + 4], bytes[pos + 5], bytes[pos + 6], bytes[pos + 7]);
    const data = bytes.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      w = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      h = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported bit depth / interlace');
      ct = data[9];
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    pos += 12 + len;
  }
  let raw = new Uint8Array(0);
  for (const d of idat) { const n = new Uint8Array(raw.length + d.length); n.set(raw); n.set(d, raw.length); raw = n; }
  const inflated = inflateSync(raw);
  const ch = CHANNELS[ct];
  const stride = w * ch;
  const rgba = new Uint8Array(w * h * 4);
  const row = new Uint8Array(stride);
  for (let y = 0; y < h; y++) {
    const f = inflated[y * (stride + 1)];
    const cur = inflated.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    // Unfilter into `row` using the previous *sample* row, not RGBA row.
    const prevRow = y === 0 ? null : unfilteredPrev;
    for (let i = 0; i < stride; i++) {
      const a = i >= ch ? row[i - ch] : 0;
      const b = prevRow ? prevRow[i] : 0;
      const c = i >= ch && prevRow ? prevRow[i - ch] : 0;
      const v = cur[i];
      row[i] = (v + (f === 0 ? 0 : f === 1 ? a : f === 2 ? b : f === 3 ? ((a + b) >> 1) : paeth(a, b, c))) & 0xff;
    }
    var unfilteredPrev = row.slice();
    // Expand the sample row to RGBA.
    const dst = y * w * 4;
    if (ct === 6) rgba.set(row, dst);
    else if (ct === 2) { for (let i = 0, s = 0; i < w; i++, s += 3) { rgba[dst + i * 4] = row[s]; rgba[dst + i * 4 + 1] = row[s + 1]; rgba[dst + i * 4 + 2] = row[s + 2]; rgba[dst + i * 4 + 3] = 255; } }
    else if (ct === 0) { for (let i = 0; i < w; i++) { const g = row[i]; rgba[dst + i * 4] = g; rgba[dst + i * 4 + 1] = g; rgba[dst + i * 4 + 2] = g; rgba[dst + i * 4 + 3] = 255; } }
    else if (ct === 4) { for (let i = 0, s = 0; i < w; i++, s += 2) { const g = row[s]; rgba[dst + i * 4] = g; rgba[dst + i * 4 + 1] = g; rgba[dst + i * 4 + 2] = g; rgba[dst + i * 4 + 3] = row[s + 1]; } }
    else if (ct === 3) {
      for (let i = 0; i < w; i++) {
        const idx = row[i] * 3;
        rgba[dst + i * 4] = plte[idx]; rgba[dst + i * 4 + 1] = plte[idx + 1]; rgba[dst + i * 4 + 2] = plte[idx + 2];
        rgba[dst + i * 4 + 3] = trns && idx / 3 < trns.length ? trns[idx / 3] : 255;
      }
    }
  }
  return { rgba, width: w, height: h };
}

// ---------------------------------------------------------------- analysis
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance']) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns,
        filters: order === 'count' ? [0] : [0, 'minsum', 'brute'] });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns,
    filters: [0, 3, 'minsum', 'pairs', 'brute'] });
  return forms;
}

// ---------------------------------------------------------------- filtering
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev ? prev[i] : 0;
    const c = i >= bpp && prev ? prev[i - bpp] : 0;
    let v;
    if (type === 1) v = cur[i] - a;
    else if (type === 2) v = cur[i] - b;
    else if (type === 3) v = cur[i] - ((a + b) >> 1);
    else v = cur[i] - paeth(a, b, c);
    out[i] = v & 0xff;
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
const PAIR_SEEN = new Uint32Array(65536);
let pairStamp = 0;
function pairsOf(row) {
  const stamp = ++pairStamp;
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const p = (row[i - 1] << 8) | row[i];
    if (PAIR_SEEN[p] !== stamp) { PAIR_SEEN[p] = stamp; n++; }
  }
  return n;
}
const BRUTE_CONTEXT = 32768;
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) { const r = new Uint8Array(stride + 1); r[0] = t; trial.push(r); }
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1));
      else cost = deflateSync(trial[t], before.length === 0
        ? { level: 4, memLevel: 9 }
        : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- optimal DEFLATE
// Optimal-parsing DEFLATE (zopfli-style, written from scratch): hash-chain
// match search recording record-breaking (length, distance) pairs per
// position, a shortest-path parse under a Huffman cost model, length-limited
// Huffman tables via package-merge, and row-aligned block splitting chosen
// by dynamic programming over per-segment token frequencies. All budgets
// are by input size; no clock, no randomness.

const LEN_BASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const LEN_EXT  = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const DIST_BASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const DIST_EXT  = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

// Lookup tables: length symbol + extra bits for a match length, dist symbol + extra bits.
const LEN_SYM = new Uint8Array(259), LEN_EB = new Uint8Array(259), LEN_EV = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const max = LEN_BASE[s] + (1 << LEN_EXT[s]) - 1;
  for (let l = LEN_BASE[s]; l <= max && l <= 258; l++) { LEN_SYM[l] = s; LEN_EB[l] = LEN_EXT[s]; LEN_EV[l] = l - LEN_BASE[s]; }
}
const DIST_SYM = new Uint8Array(32769), DIST_EB = new Uint8Array(32769), DIST_EV = new Uint16Array(32769);
for (let s = 0; s < 30; s++) {
  const max = DIST_BASE[s] + (1 << DIST_EXT[s]) - 1;
  for (let d = DIST_BASE[s]; d <= max && d <= 32768; d++) { DIST_SYM[d] = s; DIST_EB[d] = DIST_EXT[s]; DIST_EV[d] = d - DIST_BASE[s]; }
}

function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length; i++) { a = (a + data[i]) % 65521; b = (b + a) % 65521; }
  return ((b << 16) | a) >>> 0;
}

// ---- canonical Huffman codes from lengths (RFC 1951) ----
function canonicalCodes(len) {
  const n = len.length;
  const code = new Uint32Array(n);
  const blCount = new Uint16Array(16);
  for (let i = 0; i < n; i++) if (len[i]) blCount[len[i]]++;
  const nextCode = new Uint32Array(16);
  let c = 0;
  for (let b = 1; b < 16; b++) { c = (c + blCount[b - 1]) << 1; nextCode[b] = c; }
  for (let i = 0; i < n; i++) if (len[i]) code[i] = nextCode[len[i]]++;
  return code;
}

// ---- bit writer (LSB-first packing; Huffman codes are emitted MSB-first) ----
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(Math.max(1024, capacity | 0));
    this.pos = 0;
    this.bitbuf = 0;
    this.bitcnt = 0;
  }
  _grow() {
    const nb = new Uint8Array(this.buf.length * 2);
    nb.set(this.buf);
    this.buf = nb;
  }
  put(value, bits) {
    this.bitbuf |= (value << this.bitcnt) >>> 0;
    this.bitcnt += bits;
    while (this.bitcnt >= 8) {
      if (this.pos >= this.buf.length) this._grow();
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  putCode(code, len) {
    // Reverse the low `len` bits so the code's most significant bit goes first.
    let rev = 0;
    for (let i = 0; i < len; i++) rev = (rev << 1) | ((code >> i) & 1);
    this.put(rev, len);
  }
  finish() {
    if (this.bitcnt > 0) {
      if (this.pos >= this.buf.length) this._grow();
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf = 0; this.bitcnt = 0;
    }
    return this.buf.subarray(0, this.pos);
  }
}

// ---- hash-chain match search ----
// Per position, records the record-breaking (length, distance) pairs:
// the nearest candidate first, then each longer one, keeping at most MAXREC
// (the nearest plus the longest ones). Only lengths >= 3 are recorded.
// Stride probes: extra candidates at distances that are multiples of the
// filtered row stride, catching row repeats the chain walk misses.
const MAXREC = 8;
function findMatches(data, chainLimit, stride, probeGate = 128) {
  const n = data.length;
  const recLen = new Uint16Array(n * MAXREC);
  const recDist = new Uint16Array(n * MAXREC);
  const recCount = new Uint8Array(n);
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const hashAt = (i) => {
    const u = (data[i] | (data[i + 1] << 8) | (data[i + 2] << 16) | (data[i + 3] << 24)) >>> 0;
    return (Math.imul(u, 0x9e3779b1) >>> 16) & 0xffff;
  };
  const matchLen = (j, i, maxLen) => {
    let l = 0;
    while (l < maxLen && data[j + l] === data[i + l]) l++;
    return l;
  };
  const pushRec = (i, L, d, state) => {
    // state: { count, best } kept per position in local vars by caller
    if (L < 3 || L <= state.best) return;
    state.best = L;
    const base = i * MAXREC;
    if (state.count < MAXREC) {
      recLen[base + state.count] = L;
      recDist[base + state.count] = d;
      state.count++;
    } else {
      // Keep record 0 (nearest) and the last MAXREC-1: shift out index 1.
      for (let k = 1; k < MAXREC - 1; k++) {
        recLen[base + k] = recLen[base + k + 1];
        recDist[base + k] = recDist[base + k + 1];
      }
      recLen[base + MAXREC - 1] = L;
      recDist[base + MAXREC - 1] = d;
    }
  };
  const limit = n - 4;
  for (let i = 0; i <= limit; i++) {
    const h = hashAt(i);
    const maxLen = Math.min(258, n - i);
    const state = { count: 0, best: 0 };
    let j = head[h];
    let walked = 0;
    let sinceImprove = 0;
    while (j >= 0 && walked < chainLimit) {
      const dist = i - j;
      if (dist > 32768) break;
      walked++;
      if (state.best < maxLen && (state.best === 0 || data[j + state.best] === data[i + state.best])) {
        const L = matchLen(j, i, maxLen);
        if (L > state.best) { pushRec(i, L, dist, state); sinceImprove = 0; }
        else sinceImprove++;
      } else {
        sinceImprove++;
      }
      if (state.best >= maxLen) break;
      if (sinceImprove >= 32) break;
      j = prev[j];
    }
    // Stride probes: row repeats at multiples of the filtered row stride.
    if (stride > 0 && state.best < probeGate) {
      const kmax = Math.min(24, (32768 / stride) | 0);
      for (let k = 1; k <= kmax; k++) {
        const d = k * stride;
        if (d > i) break;
        const j2 = i - d;
        if (data[j2] === data[i] && data[j2 + 1] === data[i + 1]) {
          let L = 2;
          while (L < maxLen && data[j2 + L] === data[i + L]) L++;
          if (L > state.best) pushRec(i, L, d, state);
          if (state.best >= maxLen) break;
        }
      }
    }
    recCount[i] = state.count;
    prev[i] = head[h];
    head[h] = i;
  }
  return { recLen, recDist, recCount, MAXREC };
}

// Greedy seed parse (zlib-style lazy): defer a match when the next position
// has a longer one. Its frequencies seed the first cost model so literals
// are valued as cheaply as they really are in filtered screenshot data.
function greedyParse(data, matches) {
  const n = data.length;
  const { recLen, recDist, recCount, MAXREC } = matches;
  const longestAt = (i) => {
    let bestL = 0, bestD = 0;
    const cnt = recCount[i];
    for (let r = 0; r < cnt; r++) {
      const L = recLen[i * MAXREC + r];
      if (L > bestL) { bestL = L; bestD = recDist[i * MAXREC + r]; }
    }
    return [bestL, bestD];
  };
  const toks = [];
  let i = 0;
  while (i < n) {
    const [l0, d0] = longestAt(i);
    if (l0 >= 3) {
      let take = true;
      if (i + 1 < n) {
        const [l1] = longestAt(i + 1);
        if (l1 > l0) take = false;
      }
      if (take) { toks.push(-(l0 * 32769 + d0)); i += l0; continue; }
    }
    toks.push(data[i]); i++;
  }
  return toks;
}

// ---- length-limited Huffman lengths (package-merge; optimal, lengths <= maxBits) ----
// The zlib-style overflow fix is NOT safe here: with skewed frequencies it can
// leave lengths above maxBits (verified on i006: lit lengths 16/17, Kraft != 1),
// which makes inflate reject the block ("invalid code lengths set").
// Package-merge (Larmore-Hirschberg): sort symbols by frequency, build
// maxBits lists by packaging adjacent pairs and merging with the singletons,
// then a symbol's length is its number of occurrences in the packages of the
// final list (counting multiplicity inside a package).
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const len = new Uint8Array(n);
  const syms = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) syms.push(s);
  if (syms.length === 0) return len;
  if (syms.length === 1) {
    len[syms[0]] = 1;
    const other = syms[0] === 0 ? 1 : 0;
    if (other < n) len[other] = 1;
    return len;
  }
  const singletons = syms.map((s) => ({ w: freq[s], syms: [s], pkg: false }));
  singletons.sort((a, b) => a.w - b.w || a.syms[0] - b.syms[0]);
  let prev = singletons;
  for (let level = 1; level <= maxBits; level++) {
    const packaged = [];
    for (let i = 0; i + 1 < prev.length; i += 2) {
      packaged.push({ w: prev[i].w + prev[i + 1].w, syms: prev[i].syms.concat(prev[i + 1].syms), pkg: true });
    }
    const merged = [];
    let a = 0, b = 0;
    while (a < packaged.length || b < singletons.length) {
      if (b >= singletons.length) merged.push(packaged[a++]);
      else if (a >= packaged.length) merged.push(singletons[b++]);
      else if (packaged[a].w <= singletons[b].w) merged.push(packaged[a++]);
      else merged.push(singletons[b++]);
    }
    prev = merged.slice(0, 2 * syms.length - 1);
  }
  for (const it of prev) {
    if (!it.pkg) continue;
    for (const s of it.syms) len[s]++;
  }
  return len;
}

// ---- optimal parse under a cost model ----
function optimalParse(data, matches, litCost, lenCost, distCost) {
  const n = data.length;
  const { recLen, recDist, recCount, MAXREC } = matches;
  const dp = new Float64Array(n + 1).fill(Infinity);
  dp[0] = 0;
  const chLen = new Uint16Array(n + 1);   // match length ending at j (0 = literal)
  const chDist = new Uint16Array(n + 1);  // match distance ending at j
  for (let i = 0; i < n; i++) {
    const base = dp[i];
    if (base === Infinity) continue;
    // Literal.
    const lj = i + 1;
    const lcost = base + litCost[data[i]];
    if (lcost < dp[lj]) { dp[lj] = lcost; chLen[lj] = 0; chDist[lj] = 0; }
    // Matches: records are increasing lengths; record r covers lengths (prevLen, len].
    const cnt = recCount[i];
    if (!cnt) continue;
    let prevLen = 2;
    for (let r = 0; r < cnt; r++) {
      const Lr = recLen[i * MAXREC + r];
      const dr = recDist[i * MAXREC + r];
      const dcost = distCost[DIST_SYM[dr]] + DIST_EB[dr];
      for (let s = 0; s < 29; s++) {
        const bl = LEN_BASE[s];
        if (bl > Lr) break;
        let L = bl + (1 << LEN_EXT[s]) - 1;
        if (L > Lr) L = Lr;
        if (L <= prevLen) continue;
        const j = i + L;
        const c = base + lenCost[257 + s] + LEN_EB[s] + dcost;
        if (c < dp[j]) { dp[j] = c; chLen[j] = L; chDist[j] = dr; }
      }
      prevLen = Lr;
    }
  }
  // Backtrack into a token list.
  const toks = [];
  let j = n;
  while (j > 0) {
    const L = chLen[j];
    if (L === 0) { toks.push(data[j - 1]); j -= 1; }
    else { toks.push(-(L * 32769 + chDist[j])); j -= L; }
  }
  toks.reverse();
  // Tokens are stored as: literal byte (>=0), or -len followed by dist.
  return toks;
}

function tokenFrequencies(toks) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t >= 0) litFreq[t]++;
    else { const c = -t; const L = (c / 32769) | 0; const d = c % 32769; litFreq[257 + LEN_SYM[L]]++; distFreq[DIST_SYM[d]]++; }
  }
  litFreq[256] = 1; // end of block
  if (distFreq.every((x) => x === 0)) distFreq[0] = 1; // dummy distance code
  return { litFreq, distFreq };
}

function costsFromLengths(litLen, distLen) {
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = litLen[i];
  const lenCost = new Float64Array(288);
  for (let s = 0; s < 29; s++) lenCost[257 + s] = litLen[257 + s];
  const distCost = new Float64Array(30);
  for (let i = 0; i < 30; i++) distCost[i] = distLen[i];
  return { litCost, lenCost, distCost };
}

// Emit one dynamic-Huffman block from a token list.
function emitDynamic(toks, litLen, distLen) {
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  // Trim trailing zero lengths.
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i]) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 1; i--) if (distLen[i]) { hdist = i + 1; break; }
  // RLE-encode the lit+dist length sequence.
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const rle = []; // [symbol, extraValue, extraBits]
  const clFreq = new Uint32Array(19);
  {
    let i = 0;
    while (i < seq.length) {
      const v = seq[i];
      let run = 1;
      while (i + run < seq.length && seq[i + run] === v) run++;
      if (v === 0) {
        let left = run;
        while (left >= 11) { const take = Math.min(left, 138); rle.push([18, take - 11, 7]); clFreq[18]++; left -= take; }
        if (left >= 3) { rle.push([17, left - 3, 3]); clFreq[17]++; left = 0; }
        while (left > 0) { rle.push([0, 0, 0]); clFreq[0]++; left--; }
      } else {
        rle.push([v, 0, 0]); clFreq[v]++;
        let left = run - 1;
        while (left >= 3) { const take = Math.min(left, 6); rle.push([16, take - 3, 2]); clFreq[16]++; left -= take; }
        while (left > 0) { rle.push([v, 0, 0]); clFreq[v]++; left--; }
      }
      i += run;
    }
  }
  const clLen = buildLengths(clFreq, 7);
  const clCode = canonicalCodes(clLen);
  const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 4;
  for (let i = 18; i >= 4; i--) if (clLen[CL_ORDER[i]]) { hclen = i + 1; break; }
  const w = new BitWriter(toks.length + 1024);
  w.put(1, 1); w.put(2, 2); // BFINAL=1, BTYPE=10 dynamic
  w.put(hlit - 257, 5); w.put(hdist - 1, 5); w.put(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.put(clLen[CL_ORDER[i]], 3);
  for (const [s, ev, eb] of rle) { w.putCode(clCode[s], clLen[s]); if (eb) w.put(ev, eb); }
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t >= 0) w.putCode(litCode[t], litLen[t]);
    else {
      const c = -t, L = (c / 32769) | 0, d = c % 32769;
      const s = LEN_SYM[L];
      w.putCode(litCode[257 + s], litLen[257 + s]);
      if (LEN_EB[L]) w.put(LEN_EV[L], LEN_EB[L]);
      const ds = DIST_SYM[d];
      w.putCode(distCode[ds], distLen[ds]);
      if (DIST_EB[d]) w.put(DIST_EV[d], DIST_EB[d]);
    }
  }
  w.putCode(litCode[256], litLen[256]);
  return w.finish();
}

function emitFixed(toks) {
  const litCode = canonicalCodes(FIXED_LIT_LEN);
  const distCode = canonicalCodes(FIXED_DIST_LEN);
  const w = new BitWriter(toks.length + 1024);
  w.put(1, 1); w.put(1, 2); // BFINAL=1, BTYPE=01 fixed
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t >= 0) w.putCode(litCode[t], FIXED_LIT_LEN[t]);
    else {
      const c = -t, L = (c / 32769) | 0, d = c % 32769;
      const s = LEN_SYM[L];
      w.putCode(litCode[257 + s], FIXED_LIT_LEN[257 + s]);
      if (LEN_EB[L]) w.put(LEN_EV[L], LEN_EB[L]);
      const ds = DIST_SYM[d];
      w.putCode(distCode[ds], FIXED_DIST_LEN[ds]);
      if (DIST_EB[d]) w.put(DIST_EV[d], DIST_EB[d]);
    }
  }
  w.putCode(litCode[256], FIXED_LIT_LEN[256]);
  return w.finish();
}

// Full pipeline: raw bytes -> zlib stream (header + optimal deflate + adler32).

// Exact bit cost of one dynamic block from literal/distance frequencies
// (header + tokens). litFreq[256] is the end-of-block symbol (counted once).
function costFromFreq(litFreqIn, distFreqIn) {
  const litFreq = Uint32Array.from(litFreqIn);
  const distFreq = Uint32Array.from(distFreqIn);
  litFreq[256] = 1;
  if (distFreq.every((x) => x === 0)) distFreq[0] = 1;
  const litLen = buildLengths(litFreq, 15);
  const distLen = buildLengths(distFreq, 15);
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i]) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 1; i--) if (distLen[i]) { hdist = i + 1; break; }
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const clFreq = new Uint32Array(19);
  {
    let i = 0;
    while (i < seq.length) {
      const v = seq[i];
      let run = 1;
      while (i + run < seq.length && seq[i + run] === v) run++;
      if (v === 0) {
        let left = run;
        while (left >= 11) { clFreq[18]++; left -= Math.min(left, 138); }
        if (left >= 3) { clFreq[17]++; left = 0; }
        clFreq[0] += left;
      } else {
        clFreq[v]++;
        let left = run - 1;
        while (left >= 3) { clFreq[16]++; left -= Math.min(left, 6); }
        clFreq[v] += left;
      }
      i += run;
    }
  }
  const clLen = buildLengths(clFreq, 7);
  const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 4;
  for (let i = 18; i >= 4; i--) if (clLen[CL_ORDER[i]]) { hclen = i + 1; break; }
  let bits = 3 + 5 + 5 + 4 + 3 * hclen;
  {
    let i = 0;
    while (i < seq.length) {
      const v = seq[i];
      let run = 1;
      while (i + run < seq.length && seq[i + run] === v) run++;
      if (v === 0) {
        let left = run;
        while (left >= 11) { const take = Math.min(left, 138); bits += clLen[18] + 7; left -= take; }
        if (left >= 3) { bits += clLen[17] + 3; left = 0; }
        bits += left * clLen[0];
      } else {
        bits += clLen[v];
        let left = run - 1;
        while (left >= 3) { const take = Math.min(left, 6); bits += clLen[16] + 2; left -= take; }
        bits += left * clLen[v];
      }
      i += run;
    }
  }
  for (let i = 0; i < 288; i++) if (litFreq[i]) bits += litFreq[i] * litLen[i];
  for (let i = 0; i < 30; i++) if (distFreq[i]) bits += distFreq[i] * distLen[i];
  return { bits, litLen, distLen };
}

// Exact bit cost of one dynamic block for a token list (header + tokens).
function dynamicBlockCost(toks) {
  const { litFreq, distFreq } = tokenFrequencies(toks);
  return costFromFreq(litFreq, distFreq);
}

// Choose block splits by dynamic programming over candidate split points
// (every blockRows image rows). Segment cost comes from per-segment token
// frequencies, so splits land where the statistics actually change (flat vs
// textured regions), not at even intervals. Returns token-segment arrays.
// Choose block splits by dynamic programming over candidate split points
// (every blockRows image rows). Segment cost is an ENTROPY estimate from
// per-segment token frequencies (exact package-merge per candidate pair is
// far too slow: 16k pairs x ~1ms). Splits land where the statistics actually
// change (flat vs textured regions), not at even intervals.
function chooseSplits(toks, n, rowBytes, blockRows = 4, headerEst = 250) {
  if (!rowBytes || n % rowBytes !== 0) return null;
  const nRows = n / rowBytes;
  const nPts = Math.floor(nRows / blockRows) + 1;
  // Prefix frequencies + prefix extra-bits at each candidate point.
  const prefLit = [];
  const prefDist = [];
  const prefExtra = [0];
  const tokIdx = [];
  let litAcc = new Uint32Array(288);
  let distAcc = new Uint32Array(30);
  let extraAcc = 0;
  prefLit.push(litAcc.slice()); prefDist.push(distAcc.slice()); tokIdx.push(0);
  let pos = 0, pt = 1;
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t >= 0) litAcc[t]++;
    else {
      const c = -t, L = (c / 32769) | 0, d = c % 32769;
      litAcc[257 + LEN_SYM[L]]++;
      distAcc[DIST_SYM[d]]++;
      extraAcc += LEN_EB[L] + DIST_EB[d];
    }
    pos += t >= 0 ? 1 : ((-t / 32769) | 0);
    while (pt < nPts && pos >= pt * blockRows * rowBytes) {
      prefLit.push(litAcc.slice()); prefDist.push(distAcc.slice());
      prefExtra.push(extraAcc); tokIdx.push(i + 1);
      pt++;
    }
  }
  while (pt < nPts) {
    prefLit.push(litAcc.slice()); prefDist.push(distAcc.slice());
    prefExtra.push(extraAcc); tokIdx.push(toks.length);
    pt++;
  }
  const P = prefLit.length;
  const LOG2 = Math.log2;
  const HEADER_EST = headerEst; // typical dynamic-block header, bits
  const MAX_SEG_PTS = 32; // max segment length in candidate points (128 rows)
  const segCost = (a, b) => {
    let tLit = 1, tDist = 0, ent = 0;
    for (let i = 0; i < 288; i++) tLit += prefLit[b][i] - prefLit[a][i];
    for (let i = 0; i < 30; i++) tDist += prefDist[b][i] - prefDist[a][i];
    for (let i = 0; i < 288; i++) {
      const f = prefLit[b][i] - prefLit[a][i];
      if (f) ent += f * (LOG2(tLit) - LOG2(f));
    }
    if (tDist > 0) {
      for (let i = 0; i < 30; i++) {
        const f = prefDist[b][i] - prefDist[a][i];
        if (f) ent += f * (LOG2(tDist) - LOG2(f));
      }
    }
    return ent + (prefExtra[b] - prefExtra[a]) + HEADER_EST;
  };
  const best = new Float64Array(P).fill(Infinity);
  const prevPt = new Int32Array(P).fill(-1);
  best[0] = 0;
  for (let b = 1; b < P; b++) {
    const aMin = Math.max(0, b - MAX_SEG_PTS);
    for (let a = aMin; a < b; a++) {
      const c = best[a] + segCost(a, b);
      if (c < best[b]) { best[b] = c; prevPt[b] = a; }
    }
  }
  const pts = [];
  let cur = P - 1;
  while (cur > 0) { pts.push(cur); cur = prevPt[cur]; }
  pts.push(0);
  pts.reverse();
  const segs = [];
  for (let k = 0; k + 1 < pts.length; k++) {
    const a = tokIdx[pts[k]], b = tokIdx[pts[k + 1]];
    if (b > a) segs.push(toks.slice(a, b));
  }
  if (!segs.length) return null;
  return { segs, k: segs.length, bits: best[P - 1] };
}

// Split a token list into blocks at even byte intervals; pick the block count
// (1, 2, 4, 8, 16, 32) with the lowest total dynamic-block cost. Returns the
// list of per-block token arrays (each emitted as its own block).
function splitBlocks(toks, n, maxK = 16) {
  const starts = new Uint32Array(toks.length + 1);
  {
    let p = 0;
    for (let i = 0; i < toks.length; i++) {
      starts[i] = p;
      const t = toks[i];
      p += t >= 0 ? 1 : ((-t / 32769) | 0);
    }
    starts[toks.length] = p;
  }
  const total = dynamicBlockCost(toks).bits;
  let bestK = 1, bestCost = total, bestSegs = [toks];
  const kList = [2, 4, 8, 16, 32].filter((k) => k <= maxK);
  for (const K of kList) {
    const segs = [];
    let ok = true;
    for (let k = 0; k < K; k++) {
      const lo = Math.floor((k * n) / K), hi = Math.floor(((k + 1) * n) / K);
      let ia = 0;
      while (ia < toks.length && starts[ia] < lo) ia++;
      let ib = ia;
      while (ib < toks.length && starts[ib] < hi) ib++;
      if (ib === ia) { ok = false; break; }
      segs.push(toks.slice(ia, ib));
    }
    if (!ok) continue;
    let cost = 0;
    for (const sg of segs) cost += dynamicBlockCost(sg).bits;
    if (cost < bestCost) { bestCost = cost; bestK = K; bestSegs = segs; }
  }
  return { segs: bestSegs, k: bestK, bits: bestCost };
}

// Write one dynamic block into an existing BitWriter (blocks share the bit
// stream; only the final block pads to a byte boundary at finish()).
function writeDynamicBlock(w, toks, litLen, distLen, isFinal) {
  const litCode = canonicalCodes(litLen);
  const distCode = canonicalCodes(distLen);
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i]) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 1; i--) if (distLen[i]) { hdist = i + 1; break; }
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const rle = [];
  const clFreq = new Uint32Array(19);
  {
    let i = 0;
    while (i < seq.length) {
      const v = seq[i];
      let run = 1;
      while (i + run < seq.length && seq[i + run] === v) run++;
      if (v === 0) {
        let left = run;
        while (left >= 11) { const take = Math.min(left, 138); rle.push([18, take - 11, 7]); clFreq[18]++; left -= take; }
        if (left >= 3) { rle.push([17, left - 3, 3]); clFreq[17]++; left = 0; }
        while (left > 0) { rle.push([0, 0, 0]); clFreq[0]++; left--; }
      } else {
        rle.push([v, 0, 0]); clFreq[v]++;
        let left = run - 1;
        while (left >= 3) { const take = Math.min(left, 6); rle.push([16, take - 3, 2]); clFreq[16]++; left -= take; }
        while (left > 0) { rle.push([v, 0, 0]); clFreq[v]++; left--; }
      }
      i += run;
    }
  }
  const clLen = buildLengths(clFreq, 7);
  const clCode = canonicalCodes(clLen);
  const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 4;
  for (let i = 18; i >= 4; i--) if (clLen[CL_ORDER[i]]) { hclen = i + 1; break; }
  w.put(isFinal ? 1 : 0, 1); w.put(2, 2);
  w.put(hlit - 257, 5); w.put(hdist - 1, 5); w.put(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.put(clLen[CL_ORDER[i]], 3);
  for (const [s, ev, eb] of rle) { w.putCode(clCode[s], clLen[s]); if (eb) w.put(ev, eb); }
  for (let i = 0; i < toks.length; i++) {
    const t = toks[i];
    if (t >= 0) w.putCode(litCode[t], litLen[t]);
    else {
      const c = -t, L = (c / 32769) | 0, d = c % 32769;
      const sm = LEN_SYM[L];
      w.putCode(litCode[257 + sm], litLen[257 + sm]);
      if (LEN_EB[L]) w.put(LEN_EV[L], LEN_EB[L]);
      const ds = DIST_SYM[d];
      w.putCode(distCode[ds], distLen[ds]);
      if (DIST_EB[d]) w.put(DIST_EV[d], DIST_EB[d]);
    }
  }
  w.putCode(litCode[256], litLen[256]);
}

// Full pipeline: raw bytes -> zlib stream (header + optimal deflate + adler32).
// Exact bit cost of one dynamic block for a token list (header + tokens).
function optimalZlib(data, iterations = 2, stride = 0, opts = {}) {
  const probeGate = opts.probeGate ?? 128;
  const maxK = opts.maxK ?? 16;
  const chainLimit = opts.chainLimit ?? 32;
  const n = data.length;
  const matches = findMatches(data, chainLimit, stride, probeGate);
  // Seed the cost model from a greedy parse (values literals realistically).
  let toks = greedyParse(data, matches);
  let litLen, distLen;
  for (let it = 0; it < iterations; it++) {
    const { litFreq, distFreq } = tokenFrequencies(toks);
    litLen = buildLengths(litFreq, 15);
    distLen = buildLengths(distFreq, 15);
    const costs = costsFromLengths(litLen, distLen);
    toks = optimalParse(data, matches, costs.litCost, costs.lenCost, costs.distCost);
  }
  // Choose block splitting on the final token list, then emit all segments
  // into one shared bit stream (only the final block is marked final).
  const split = stride > 0 ? chooseSplits(toks, n, stride, 4, opts.headerEst ?? 250) : null;
  const { segs } = split ?? splitBlocks(toks, n, maxK);
  const w = new BitWriter(n + 4096);
  for (let s = 0; s < segs.length; s++) {
    const { litFreq, distFreq } = tokenFrequencies(segs[s]);
    const ll = buildLengths(litFreq, 15);
    const dl = buildLengths(distFreq, 15);
    writeDynamicBlock(w, segs[s], ll, dl, s === segs.length - 1);
  }
  const raw = w.finish();
  const fix = emitFixed(toks);
  const useRaw = raw.length <= fix.length ? raw : fix;
  const out = new Uint8Array(2 + useRaw.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(useRaw, 2);
  const a = adler32(data);
  out[2 + useRaw.length] = (a >>> 24) & 0xff; out[3 + useRaw.length] = (a >>> 16) & 0xff;
  out[4 + useRaw.length] = (a >>> 8) & 0xff; out[5 + useRaw.length] = a & 0xff;
  return out;
}

// ---------------------------------------------------------------- screening
const chunkBytes = (f) => (f.plte === null ? 0 : 12 + f.plte.length) + (f.trns === null ? 0 : 12 + f.trns.length);
function compressImage(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      // Rank with a fast deflate; the winner is re-compressed at level 9.
      const probe = deflateSync(data, { level: 1, memLevel: 8 });
      const bytes = probe.length + chunks;
      if (best === null || bytes < best.bytes) best = { form, data, bytes };
    }
  }
  const rowBytes = width * best.form.bpp + 1;
  const zlib = optimalZlib(best.data, 2, rowBytes, { probeGate: 258 });
  const parts = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) parts.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) parts.push(['tRNS', best.form.trns]);
  parts.push(['IDAT', new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length)]);
  parts.push(['IEND', new Uint8Array(0)]);
  return pngOf(parts.map(([t, d]) => chunk(t, d)));
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), compressImage(image.rgba, image.width, image.height));
}
