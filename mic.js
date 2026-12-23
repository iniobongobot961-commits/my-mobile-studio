// Captures the microphone sample by sample, stamped with the studio clock, so layers line up.
class Mic extends AudioWorkletProcessor { constructor() { super(); this.b = new Float32Array(4096); this.n = 0; this.t = 0; }
  process(i) { const c = i[0][0]; if (c) { if (!this.n) this.t = currentTime; this.b.set(c, this.n); this.n += c.length; if (this.n + 128 > 4096) { const d = this.b.slice(0, this.n); this.port.postMessage({ t: this.t, d }, [d.buffer]); this.n = 0; } } return true; } }
registerProcessor('mic', Mic);
