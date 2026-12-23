// My Mobile Studio by IniArt: the voice engine. Runs in a worker so the screen never freezes.
'use strict';
const SCALES = { major: [0, 2, 4, 5, 7, 9, 11], minor: [0, 2, 3, 5, 7, 8, 10], chromatic: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] };
const midi = f => 69 + 12 * Math.log2(f / 440), hz = m => 440 * 2 ** ((m - 69) / 12);

function fft(re, im, inv) {
  const n = re.length;
  for (let i = 1, j = 0; i < n; i++) { let b = n >> 1; for (; j & b; b >>= 1) j ^= b; j ^= b; if (i < j) { let t = re[i]; re[i] = re[j]; re[j] = t; t = im[i]; im[i] = im[j]; im[j] = t; } }
  for (let len = 2; len <= n; len <<= 1) {
    const h = len >> 1, a = (inv ? 2 : -2) * Math.PI / len, cr = Math.cos(a), ci = Math.sin(a);
    for (let i = 0; i < n; i += len) { let wr = 1, wi = 0; for (let k = i; k < i + h; k++) { const q = k + h, xr = re[q] * wr - im[q] * wi, xi = re[q] * wi + im[q] * wr; re[q] = re[k] - xr; im[q] = im[k] - xi; re[k] += xr; im[k] += xi; const t = wr * cr - wi * ci; wi = wr * ci + wi * cr; wr = t; } }
  }
  if (inv) for (let i = 0; i < n; i++) { re[i] /= n; im[i] /= n; }
}

// Pitch every 10 ms (0 = no clear note). YIN on a reduced copy, then refined on the original.
function pitch(x, sr) {
  const d = Math.max(1, Math.round(sr / 16000)), r = sr / d, n = Math.floor(x.length / d), y = new Float32Array(n);
  for (let i = 0; i < n; i++) { let s = 0; for (let k = 0; k < d; k++) s += x[i * d + k]; y[i] = s / d; }
  const hop = sr * .01, F = Math.floor(x.length / hop), f0 = new Float32Array(F), max = Math.floor(r / 65), min = Math.floor(r / 1050), W = max * 2, D = new Float32Array(max + 2);
  let peak = 0; for (let i = 0; i < n; i++) peak = Math.max(peak, Math.abs(y[i]));
  const quiet = Math.max(1e-5, (peak * .015) ** 2);
  for (let f = 0; f < F; f++) {
    const c = Math.floor(f * hop / d), s = c - max - (max >> 1); if (s < 0 || s + W + max + 1 >= n) continue;
    let e = 0; for (let i = s; i < s + W; i++) e += y[i] * y[i]; if (e / W < quiet) continue;
    let run = 0, best = 0; D[0] = 1;
    for (let l = 1; l <= max + 1; l++) { let q = 0; for (let i = s; i < s + W; i += 2) { const v = y[i] - y[i + l]; q += v * v; } run += q; D[l] = run ? q * l / run : 1; }
    for (let l = Math.max(2, min); l <= max; l++) if (D[l] < .14) { while (l < max && D[l + 1] < D[l]) l++; best = l; break; }
    if (!best) { let m = .3; for (let l = Math.max(2, min); l <= max; l++) if (D[l] < m && D[l] <= D[l - 1] && D[l] <= D[l + 1]) { m = D[l]; best = l; } }
    if (!best) continue;
    const C = Math.floor(f * hop), L = best * d, w = Math.min(2048, Math.max(512, L * 2)), a = C - ((w + L) >> 1); if (a < 0 || a + w + L + d + 2 >= x.length) { f0[f] = r / best; continue; }
    const E = l => { let q = 0; for (let i = a; i < a + w; i += 2) { const v = x[i] - x[i + l]; q += v * v; } return q; };
    let bl = L, bv = Infinity; for (let l = L - d; l <= L + d; l++) { const v = E(l); if (v < bv) { bv = v; bl = l; } }
    const p = E(bl - 1), q = E(bl + 1), den = p - 2 * bv + q; f0[f] = sr / (bl + (den > 0 ? Math.max(-.5, Math.min(.5, .5 * (p - q) / den)) : 0));
  }
  // remove single-frame jumps and very short blips
  const g = f0.slice(); for (let i = 2; i < F - 2; i++) if (f0[i]) { const v = [f0[i - 2], f0[i - 1], f0[i], f0[i + 1], f0[i + 2]].filter(Boolean).sort((a, b) => a - b); if (v.length < 3) g[i] = 0; else { const m = v[v.length >> 1]; if (Math.abs(12 * Math.log2(f0[i] / m)) > 3) g[i] = m; } }
  return g;
}

const near = (m, key, sc) => { let b = 0, bd = 99; const o = Math.floor((m - key) / 12); for (let k = o - 1; k <= o + 1; k++) for (const s of sc) { const v = key + 12 * k + s, d = Math.abs(v - m); if (d < bd) { bd = d; b = v; } } return b; };
const step = (note, deg, key, sc) => { const o = Math.floor((note - key) / 12), p = note - key - 12 * o; let i = sc.indexOf(p); if (i < 0) i = sc.reduce((b, s, k) => Math.abs(s - p) < Math.abs(sc[b] - p) ? k : b, 0); const t = i + deg, w = Math.floor(t / sc.length); return key + 12 * (o + w) + sc[t - w * sc.length]; };

// How much to move the pitch (semitones) at each frame.
function plan(f0, o) {
  const sc = SCALES[o.scale] || SCALES.major, n = f0.length, out = new Float32Array(n), a = Math.exp(-1 / Math.max(.01, (o.speed ?? 40) / 10)); let cur = 0, note = null, gap = 99;
  for (let i = 0; i < n; i++) {
    if (!f0[i]) { gap++; if (gap > 6) note = null; out[i] = cur; continue; }
    const m = midi(f0[i]); let t = near(m, o.key || 0, sc); if (note != null && t !== note && Math.abs(m - note) < Math.abs(m - t) + .35) t = note; // stay on a note through vibrato
    const c = (t - m) * (o.tune || 0); cur = gap > 6 ? c : cur * a + c * (1 - a); note = t; gap = 0;
    out[i] = cur + (o.harmony ? step(t, o.harmony, o.key || 0, sc) - t : 0) + (o.shift || 0);
  }
  // hold the nearest value through breaths, so consonants do not jump
  let prev = 0; for (let i = 0; i < n; i++) if (f0[i]) prev = out[i]; else out[i] = prev;
  return out;
}

// Pitch-synchronous overlap-add: moves the note but keeps the person's own tone (form changes the tone).
function psola(x, sr, f0, semi, form) {
  const N = x.length, hop = sr * .01, out = new Float32Array(N), P0 = Math.round(sr * .008), marks = [], per = [], vo = [];
  const at = t => Math.min(f0.length - 1, Math.max(0, Math.round(t / hop)));
  let t = P0, last = false;
  while (t < N - P0) {
    const f = f0[at(t)];
    if (f) {
      const p = sr / f; let c = t;
      if (!last) { let b = -1; for (let i = Math.floor(t); i < t + p && i < N; i++) if (x[i] > b) { b = x[i]; c = i; } }
      else { const w = Math.max(1, Math.floor(p * .12)); let b = -9; for (let i = Math.floor(t - w); i <= t + w && i < N; i++) { const v = x[i] - .3 * Math.abs(i - t) / w * Math.abs(x[i]); if (v > b) { b = v; c = i; } } }
      marks.push(c); per.push(p); vo.push(1); t = c + p; last = true;
    } else { marks.push(Math.floor(t)); per.push(P0); vo.push(0); t += P0; last = false; }
  }
  if (!marks.length) return x.slice();
  let k = 0, o = marks[0];
  while (o < N) {
    while (k + 1 < marks.length && Math.abs(marks[k + 1] - o) <= Math.abs(marks[k] - o)) k++;
    const p = per[k], v = vo[k], ratio = v ? 2 ** (semi[at(marks[k])] / 12) : 1, np = p / ratio, fr = form, half = p / Math.max(1, v ? 1 : 1), g = Math.min(1.6, np / p), c = marks[k], L = Math.floor(half), oi = Math.round(o);
    for (let i = -L; i <= L; i++) { const q = oi + i; if (q < 0 || q >= N) continue; const s = c + i * fr, j = Math.floor(s); if (j < 0 || j + 1 >= N) continue; const w = .5 + .5 * Math.cos(Math.PI * i / half); out[q] += (x[j] + (x[j + 1] - x[j]) * (s - j)) * w * g; }
    o += np;
  }
  return out;
}

// Learns the steady room noise from the quietest moments and turns it down.
function clean(x, amt) {
  const n = 2048, h = 512, F = Math.ceil(x.length / h) + 4, B = n / 2 + 1, win = new Float32Array(n), S = new Float32Array(F * 48), out = new Float32Array(x.length); for (let i = 0; i < n; i++) win[i] = Math.sqrt(.5 - .5 * Math.cos(2 * Math.PI * i / n));
  const re = new Float64Array(n), im = new Float64Array(n), load = f => { const s = (f - 3) * h; for (let i = 0; i < n; i++) { const j = s + i; re[i] = j >= 0 && j < x.length ? x[j] * win[i] : 0; im[i] = 0; } fft(re, im); };
  const E = []; for (let f = 0; f < F; f++) { const s = (f - 3) * h; let e = 0, c = 0; for (let i = 0; i < n; i += 4) { const j = s + i; if (j >= 0 && j < x.length) { e += x[j] * x[j]; c++; } } E.push([c > n / 8 ? e / c : 9, f]); }
  const q = E.filter(e => e[0] < 9 && e[0] > 1e-12).sort((a, b) => a[0] - b[0]).slice(0, Math.max(6, Math.floor(F * .08))), nz = new Float32Array(B); if (!q.length) return x.slice();
  for (const [, f] of q) { load(f); for (let k = 0; k < B; k++) nz[k] += Math.hypot(re[k], im[k]) / q.length; }
  // if the quietest part is nearly as loud as the singing there is no silence to learn from: go gently
  const med = E.map(e => e[0]).sort((a, b) => a - b)[F >> 1], safe = Math.min(1, Math.max(0, Math.log10(Math.max(1, med / (q[q.length - 1][0] + 1e-12))) / 1.2)), k2 = amt * 2.2 * safe, floor = 1 - amt * .93, G = new Float32Array(B).fill(1);
  for (let f = 0; f < F; f++) {
    load(f); for (let k = 0; k < B; k++) { const m = Math.hypot(re[k], im[k]) + 1e-12, g = Math.max(floor, 1 - k2 * nz[k] / m); G[k] = g > G[k] ? G[k] * .3 + g * .7 : G[k] * .75 + g * .25; }
    for (let k = 0; k < B; k++) { const g = (G[Math.max(0, k - 1)] + G[k] * 2 + G[Math.min(B - 1, k + 1)]) / 4; re[k] *= g; im[k] *= g; if (k && k < n / 2) { re[n - k] = re[k]; im[n - k] = -im[k]; } }
    fft(re, im, true); const s = (f - 3) * h; for (let i = 0; i < n; i++) { const j = s + i; if (j >= 0 && j < x.length) out[j] += re[i] * win[i] * .5; }
  }
  return out;
}

// Studio polish: balances the tone towards a finished vocal, softens "s", tames "p" pops and steadies the level.
function polish(x, sr, amt) {
  const n = 2048, h = 512, F = Math.ceil(x.length / h) + 4, B = n / 2 + 1, win = new Float32Array(n), out = new Float32Array(x.length), re = new Float64Array(n), im = new Float64Array(n), hzb = sr / n;
  for (let i = 0; i < n; i++) win[i] = Math.sqrt(.5 - .5 * Math.cos(2 * Math.PI * i / n));
  const load = f => { const s = (f - 3) * h; for (let i = 0; i < n; i++) { const j = s + i; re[i] = j >= 0 && j < x.length ? x[j] * win[i] : 0; im[i] = 0; } fft(re, im); };
  const fc = [100, 160, 250, 400, 630, 1000, 1600, 2500, 4000, 6300, 10000, 14000], want = [-7, -2, 0, 0, -2, -6, -9, -11, -13, -16, -21, -27], K = fc.length, band = new Int8Array(B).fill(-1);
  for (let k = 1; k < B; k++) { const f = k * hzb; if (f < 80 || f > 16500) continue; let b = 0; for (let i = 1; i < K; i++) if (Math.abs(Math.log(f / fc[i])) < Math.abs(Math.log(f / fc[b]))) b = i; band[k] = b; }
  const P = new Float32Array(F * K), T = new Float32Array(F), Lo = new Float32Array(F), Es = new Float32Array(F), Md = new Float32Array(F);
  for (let f = 0; f < F; f++) { load(f); for (let k = 1; k < B; k++) { const p = re[k] * re[k] + im[k] * im[k], q = k * hzb; T[f] += p; if (q < 130) Lo[f] += p; if (q > 4800 && q < 11000) Es[f] += p; if (q > 300 && q < 3500) Md[f] += p; if (band[k] >= 0) P[f * K + band[k]] += p; } }
  const sorted = Float32Array.from(T).sort(), top = sorted[Math.floor(F * .95)] || 0; if (top < 1e-9) return x.slice();
  const on = f => T[f] > top * .004, floorT = sorted[Math.floor(F * .06)] || 0;
  // tone: average of the sung parts, compared with a finished vocal
  const avg = new Float64Array(K), low = new Float64Array(K); let c = 0, cq = 0; for (let f = 0; f < F; f++) { if (on(f)) { c++; for (let b = 0; b < K; b++) avg[b] += P[f * K + b]; } else if (T[f] <= floorT * 2) { cq++; for (let b = 0; b < K; b++) low[b] += P[f * K + b]; } }
  const dB = v => 10 * Math.log10(v + 1e-20), a = [...avg].map(v => dB(v / Math.max(1, c))), q = [...low].map(v => cq ? dB(v / cq) : -200), ref = (a[2] + a[3] + a[4]) / 3 - (want[2] + want[3] + want[4]) / 3;
  let eq = a.map((v, b) => { let g = Math.max(-8, Math.min(8, want[b] + ref - v)); if (g > 0) g *= Math.max(0, Math.min(1, (v - q[b] - 8) / 14)); return g * amt; }); // never lifts a band that is mostly noise
  eq = eq.map((v, i) => (v * 4 + (eq[i - 1] ?? v) + (eq[i + 1] ?? v)) / 6);
  const G = new Float32Array(B); for (let k = 0; k < B; k++) { const f = Math.max(fc[0], Math.min(fc[K - 1], k * hzb)); let i = 0; while (i < K - 2 && fc[i + 1] < f) i++; const u = Math.log(f / fc[i]) / Math.log(fc[i + 1] / fc[i]); G[k] = 10 ** ((eq[i] + (eq[i + 1] - eq[i]) * u) / 20); }
  // level: a slow hand on the fader
  const R = new Float32Array(F), lev = new Float32Array(F); let s = 0, act = []; for (let f = 0; f < F; f++) { s = s * .965 + T[f] * .035; R[f] = s; } for (let f = 0; f < F; f++) if (on(f)) act.push(R[Math.min(F - 1, f + 14)]); act.sort((p, r) => p - r); const mid = act[act.length >> 1] || top; let g = 1;
  for (let f = 0; f < F; f++) { const r = R[Math.min(F - 1, f + 14)], t = on(f) ? Math.max(.5, Math.min(2.2, (mid / (r + 1e-12)) ** (.3 * amt))) : Math.min(1, g); g += (t - g) * .04; lev[f] = g; }
  let es = 1, pl = 1; const el = [], eh = []; for (let f = 0; f < F; f++) if (on(f)) el.push(Es[f] / (T[f] + 1e-12)); el.sort((p, r) => p - r); const usual = el[Math.floor(el.length * .5)] || 0;
  for (let f = 0; f < F; f++) {
    load(f); const harsh = Es[f] / (T[f] + 1e-12), lim = Math.max(.16, usual * 3), te = harsh > lim && Es[f] > top * .0015 ? Math.max(1 - .68 * amt, (lim / harsh) ** (.75 * amt)) : 1; es += (te - es) * (te < es ? .85 : .35);
    const pop = Lo[f] / (T[f] + 1e-12), tp = pop > .55 && Lo[f] > top * .05 && Md[f] < Lo[f] * .5 ? 1 - .85 * amt : 1; pl += (tp - pl) * (tp < pl ? .9 : .25);
    for (let k = 0; k < B; k++) { const v = k * hzb; let z = G[k] * lev[f]; if (v > 4200) z *= v > 5200 ? es : 1 + (es - 1) * (v - 4200) / 1000; if (v < 200) z *= v < 130 ? pl : 1 + (pl - 1) * (200 - v) / 70; re[k] *= z; im[k] *= z; if (k && k < n / 2) { re[n - k] = re[k]; im[n - k] = -im[k]; } }
    fft(re, im, true); const o = (f - 3) * h; for (let i = 0; i < n; i++) { const j = o + i; if (j >= 0 && j < x.length) out[j] += re[i] * win[i] * .5; }
  }
  let p0 = 0, p1 = 0; for (let i = 0; i < x.length; i++) { p0 = Math.max(p0, Math.abs(x[i])); p1 = Math.max(p1, Math.abs(out[i])); } if (p1 > .98) { const z = .98 / p1; for (let i = 0; i < out.length; i++) out[i] *= z; }
  return out;
}

// Finds the key of a beat or a voice.
function findKey(x, sr) {
  const n = 8192, d = Math.max(1, Math.round(sr / 11025)), r = sr / d, L = Math.floor(x.length / d), c = new Float64Array(12), re = new Float64Array(n), im = new Float64Array(n), hopN = Math.max(n / 2, Math.floor(L / 200));
  for (let s = 0; s + n < L; s += hopN) {
    for (let i = 0; i < n; i++) { let v = 0; for (let k = 0; k < d; k++) v += x[(s + i) * d + k]; re[i] = v / d * (.5 - .5 * Math.cos(2 * Math.PI * i / n)); im[i] = 0; } fft(re, im);
    const t = new Float64Array(12); let z = 0; for (let k = 1; k < n / 2; k++) { const f = k * r / n; if (f < 80 || f > 1500) continue; const m = Math.hypot(re[k], im[k]); t[((Math.round(midi(f)) % 12) + 12) % 12] += m; z += m; } if (z) for (let i = 0; i < 12; i++) c[i] += t[i] / z;
  }
  const P = { major: [6.35, 2.23, 3.48, 2.33, 4.38, 4.09, 2.52, 5.19, 2.39, 3.66, 2.29, 2.88], minor: [6.33, 2.68, 3.52, 5.38, 2.6, 3.53, 2.54, 4.75, 3.98, 2.69, 3.34, 3.17] }, mc = c.reduce((a, b) => a + b) / 12; let best = { key: 0, scale: 'major', score: -2 };
  for (const s in P) { const mp = P[s].reduce((a, b) => a + b) / 12; for (let k = 0; k < 12; k++) { let a = 0, b = 0, e = 0; for (let i = 0; i < 12; i++) { const u = c[(i + k) % 12] - mc, v = P[s][i] - mp; a += u * v; b += u * u; e += v * v; } const q = a / Math.sqrt(b * e || 1); if (q > best.score) best = { key: k, scale: s, score: q }; } }
  return best;
}

function processVoice(x, sr, o) {
  let y = o.clean ? clean(x, o.clean) : x; if (o.polish) y = polish(y, sr, o.polish); const form = 2 ** ((o.form || 0) / 12);
  if (o.tune || o.harmony || o.shift || o.form) { const f0 = pitch(y, sr); y = psola(y, sr, f0, plan(f0, o), form); }
  return y === x ? x.slice() : y;
}

if (typeof module !== 'undefined') module.exports = { polish, pitch, plan, psola, clean, findKey, processVoice, midi, hz, fft };
else self.onmessage = e => { const { id, job, x, sr, o } = e.data; try { if (job === 'voice') { const y = processVoice(x, sr, o); self.postMessage({ id, y }, [y.buffer]); } else self.postMessage({ id, y: findKey(x, sr) }); } catch (err) { self.postMessage({ id, error: String(err.message || err) }); } };
