/*
 * Knowledge graph atlas viewer.
 *
 * Renders every declaration of the library and its pinned mathlib as a point on a hierarchical
 * map (WebGL), with semantic-zoom labels, dependency curves and traces drawn on a 2D overlay.
 * Data is static and sharded (see scripts/knowledge_graph.py); only the shards needed for the
 * current selection are fetched. No third-party code is used.
 */
(() => {
  'use strict';

  const host = document.getElementById('kg');
  if (!host) return;
  const BASE = host.dataset.base || '';
  const DATA = BASE + 'data/';
  const stage = host.querySelector('.kg-stage');
  const canvas = host.querySelector('.kg-canvas');
  const overlay = host.querySelector('.kg-labels');
  const statusEl = host.querySelector('.kg-status');
  const side = host.querySelector('.kg-side');
  const panel = host.querySelector('.kg-panel');
  const ctx2d = overlay.getContext('2d');

  // Edge kinds are indices into meta.edge_kinds: statement, proof, mention, source, namespace.
  const EDGE_STYLE = [
    { color: '#00654f', dash: [], width: 1.5 },
    { color: '#5f7480', dash: [], width: 1.1 },
    { color: '#b0521a', dash: [6, 4], width: 1.2 },
    { color: '#6d4a92', dash: [2, 3], width: 1.3 },
    { color: '#b0521a', dash: [1, 3], width: 1.1 },
  ];
  const SHAPE = { theorem: 0, definition: 1, abbrev: 1, opaque: 1, structure: 2, class: 2, inductive: 2, instance: 3, axiom: 4, other: 0 };
  const KIND_GROUPS = [
    ['Theorems', ['theorem']],
    ['Definitions', ['definition', 'abbrev', 'opaque']],
    ['Types & classes', ['structure', 'class', 'inductive']],
    ['Instances', ['instance']],
    ['Axioms & other', ['axiom', 'other']],
  ];
  const INK = [23, 42, 51];
  const PAPER = [248, 246, 239];
  const MAX_SCALE = 120;
  const MARK = { normal: 0, dim: 1, near: 2, selected: 3, hidden: 4, traced: 5 };

  // ---------------------------------------------------------------- data
  let meta = null;
  let N = 0;
  let X, Y, MOD, KIND, FLAGS, RANK;
  let names = null;
  let lower = null;
  let moduleOf = null; // module index per node (alias of MOD)
  const clusterColor = [];
  const moduleCluster = [];
  let projectFlag = 1;
  const edgeCache = new Map();
  const detailCache = new Map();
  const sourceCache = new Map();

  const view = { cx: 0, cy: 0, scale: 1, w: 1, h: 1, dpr: 1 };
  const ui = {
    selected: -1,
    hover: -1,
    focus: null, // Set of node ids highlighted (topic, trace, neighbourhood)
    trace: null, // { root, direction, parent: Map, depth: Map }
    neighbours: null, // { out: [[t,k]], in: [[s,k]] }
    edgeOn: [true, true, true, true, true],
    scope: 'all',
    kinds: new Set(['theorem', 'definition', 'abbrev', 'opaque', 'structure', 'class', 'inductive', 'instance', 'axiom', 'other']),
    deprecated: false,
    routes: true,
  };
  let marks = null; // Uint8Array per node
  let dirty = true;
  let infoDirty = true;

  const fetchJSON = (path) => fetch(DATA + path).then((r) => { if (!r.ok) throw new Error(path); return r.json(); });
  const fetchBuffer = (path) => fetch(DATA + path).then((r) => { if (!r.ok) throw new Error(path); return r.arrayBuffer(); });

  function shardOf(starts, node) {
    let lo = 0;
    let hi = starts.length - 1;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (starts[mid] <= node) lo = mid; else hi = mid - 1;
    }
    return lo;
  }

  function decodeEdges(buffer, first, count) {
    const bytes = new Uint8Array(buffer);
    let p = 0;
    const read = () => {
      let value = 0;
      let shift = 0;
      let byte;
      do {
        byte = bytes[p++];
        value += (byte & 0x7f) * 2 ** shift;
        shift += 7;
      } while (byte & 0x80);
      return value;
    };
    const lists = [];
    for (let i = 0; i < count; i++) {
      const pair = [];
      for (let side = 0; side < 2; side++) {
        const n = read();
        const targets = new Int32Array(n);
        const kinds = new Uint8Array(n);
        let previous = 0;
        for (let j = 0; j < n; j++) {
          const v = read();
          previous += Math.floor(v / 8);
          targets[j] = previous;
          kinds[j] = v % 8;
        }
        pair.push({ targets, kinds });
      }
      lists.push(pair);
    }
    return { first, lists };
  }

  function edges(node) {
    const starts = meta.edge_shards;
    const shard = shardOf(starts, node);
    if (!edgeCache.has(shard)) {
      const first = starts[shard];
      const count = (shard + 1 < starts.length ? starts[shard + 1] : N) - first;
      edgeCache.set(shard, fetchBuffer(meta.edge_paths[shard]).then((b) => decodeEdges(b, first, count)));
    }
    return edgeCache.get(shard).then((s) => {
      const [out, inc] = s.lists[node - s.first];
      return { out, in: inc };
    });
  }

  function details(node) {
    const starts = meta.detail_shards;
    const shard = shardOf(starts, node);
    if (!detailCache.has(shard)) detailCache.set(shard, fetchJSON(meta.detail_paths[shard]));
    return detailCache.get(shard).then((rows) => rows[node - starts[shard]]);
  }

  // ---------------------------------------------------------------- helpers
  const el = (tag, attrs = {}, ...children) => {
    const node = document.createElement(tag);
    for (const [key, value] of Object.entries(attrs)) {
      if (value === null || value === undefined || value === false) continue;
      if (key === 'class') node.className = value;
      else if (key.startsWith('on')) node.addEventListener(key.slice(2), value);
      else if (key === 'text') node.textContent = value;
      else node.setAttribute(key, value === true ? '' : value);
    }
    for (const child of children.flat()) {
      if (child === null || child === undefined || child === false) continue;
      node.append(child instanceof Node ? child : document.createTextNode(String(child)));
    }
    return node;
  };
  const escapeHtml = (s) => String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const hexRgb = (hex) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16));
  const mix = (a, b, t) => a.map((v, i) => Math.round(v * (1 - t) + b[i] * t));
  const rgba = (c, a) => `rgba(${c[0]},${c[1]},${c[2]},${a})`;
  const fmt = (n) => n.toLocaleString('en');
  const shortName = (name) => {
    const parts = name.split('.');
    return parts.length > 1 ? parts.slice(-1)[0] : name;
  };
  const isProject = (node) => (FLAGS[node] & projectFlag) !== 0;
  const kindName = (node) => meta.kinds[KIND[node]];
  const moduleName = (node) => meta.modules[MOD[node]][0];
  const modulePath = (module) => module.replace(/\./g, '/') + '.lean';
  const anchor = (name) => encodeURIComponent(name).replace(/%2E/gi, '.');

  // Markdown subset used by Lean docstrings: paragraphs, code, emphasis, links, citations, TeX.
  function prose(text) {
    const wrap = el('div', { class: 'kg-prose' });
    const blocks = String(text).trim().split(/\n\s*\n/);
    for (const block of blocks) {
      if (/^```/.test(block)) {
        wrap.append(el('pre', { class: 'kg-wrap' }, block.replace(/^```\w*\n?|```$/g, '')));
        continue;
      }
      let html = escapeHtml(block.replace(/\n/g, ' '));
      const codes = [];
      html = html.replace(/`([^`]+)`/g, (_, c) => { codes.push(c); return `\u0000${codes.length - 1}\u0000`; });
      html = html
        .replace(/\$\$([^$]+)\$\$|\$([^$]+)\$/g, (_, a, b) => `<span class="kg-tex">${a || b}</span>`)
        .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
        .replace(/(^|[\s(])\*([^*\s][^*]*)\*/g, '$1<em>$2</em>')
        .replace(/\[([^\]]+)\]\((https?:\/\/[^)\s]+)\)/g, '<a href="$2" rel="noopener">$1</a>')
        .replace(/\[([A-Za-z][\w-]*\d{4}[a-z]?)\]/g, (m, key) => {
          const source = meta.sources[key];
          return source && source.url ? `<a href="${escapeHtml(source.url)}" rel="noopener" title="${escapeHtml(source.title)}">[${key}]</a>` : m;
        })
        .replace(/\u0000(\d+)\u0000/g, (_, i) => `<code>${codes[+i]}</code>`);
      const p = document.createElement(/^#{1,6}\s/.test(block) ? 'h4' : 'p');
      p.innerHTML = html.replace(/^#{1,6}\s*/, '');
      wrap.append(p);
    }
    return wrap;
  }

  // Lightweight Lean highlighting for source and statements.
  const LEAN_KEYWORDS = /\b(theorem|lemma|def|abbrev|instance|structure|class|inductive|where|by|fun|have|show|from|let|in|if|then|else|match|with|calc|obtain|intro|intros|exact|refine|apply|rw|simp|simpa|linarith|nlinarith|positivity|omega|aesop|constructor|use|rcases|rintro|cases|induction|private|protected|noncomputable|variable|open|namespace|section|end|example|termination_by|decreasing_by|at|only|using|this)\b/g;
  function leanCode(text) {
    const pre = el('pre');
    const html = escapeHtml(text)
      .replace(/(--[^\n]*)/g, '\u0001$1\u0002')
      .replace(/(\/-[\s\S]*?-\/)/g, '\u0001$1\u0002');
    const parts = html.split(/(\u0001[\s\S]*?\u0002)/);
    pre.innerHTML = parts.map((part) => part.startsWith('\u0001')
      ? `<span style="color:#6b7c74;font-style:italic">${part.slice(1, -1)}</span>`
      : part.replace(LEAN_KEYWORDS, '<span style="color:#00654f;font-weight:600">$1</span>')).join('');
    return pre;
  }

  // ---------------------------------------------------------------- WebGL
  let gl = null;
  const programs = {};
  const buffers = {};
  let territoryCount = 0;

  const POINT_VS = `
    attribute vec2 a_pos; attribute vec4 a_color; attribute vec4 a_info;
    uniform vec2 u_center; uniform float u_scale; uniform vec2 u_size; uniform float u_dpr; uniform float u_base;
    uniform float u_focus;
    varying vec4 v_color; varying float v_shape; varying float v_style; varying float v_mark;
    void main() {
      vec2 p = (a_pos - u_center) * u_scale;
      gl_Position = vec4(p.x / (u_size.x * 0.5), -p.y / (u_size.y * 0.5), 0.0, 1.0);
      float rank = a_info.x * 255.0;
      float mark = floor(a_info.w * 255.0 + 0.5);
      float style = floor(a_info.z * 255.0 + 0.5);
      float size = u_base * (0.7 + rank / 255.0 * 1.9);
      if (mod(style, 2.0) > 0.5) size *= 1.35;
      if (mark == 4.0) { gl_Position = vec4(2.0, 2.0, 2.0, 1.0); gl_PointSize = 0.0; }
      else if (mark == 3.0) size = max(size * 1.9, 11.0);
      else if (mark == 2.0 || mark == 5.0) size = max(size * 1.35, 5.5);
      else if (mark == 1.0) size = max(size * 0.8, 1.0);
      gl_PointSize = clamp(size, 1.0, 40.0) * u_dpr;
      v_color = a_color; v_shape = floor(a_info.y * 255.0 + 0.5); v_style = style; v_mark = mark;
    }`;
  const POINT_FS = `
    precision mediump float;
    varying vec4 v_color; varying float v_shape; varying float v_style; varying float v_mark;
    void main() {
      vec2 q = gl_PointCoord * 2.0 - 1.0;
      float d;
      if (v_shape == 1.0) d = max(abs(q.x), abs(q.y)) * 1.12;
      else if (v_shape == 2.0) d = (abs(q.x) + abs(q.y)) * 0.92;
      else if (v_shape == 4.0) d = max(abs(q.x) * 1.15 + q.y * 0.55, -q.y * 1.1);
      else d = length(q);
      if (d > 1.0) discard;
      float edge = smoothstep(1.0, 0.82, d);
      vec3 ink = vec3(0.09, 0.16, 0.2);
      vec3 c = v_color.rgb;
      float a = edge;
      if (v_shape == 3.0 && d < 0.45) a *= 0.25;
      if (d > 0.72) c = mix(c, ink, 0.35);
      if (mod(floor(v_style / 2.0), 2.0) > 0.5 && d > 0.62) c = mix(c, vec3(0.55, 0.38, 0.02), 0.85);
      if (v_mark == 1.0) { c = mix(c, vec3(0.97, 0.965, 0.94), 0.7); a *= 0.45; }
      if (v_mark == 3.0) { c = d > 0.6 ? ink : c; }
      if (v_mark == 5.0 && d > 0.7) c = vec3(0.0, 0.4, 0.31);
      gl_FragColor = vec4(c * a, a);
    }`;
  const DISC_VS = `
    attribute vec2 a_corner; attribute vec3 a_circle; attribute vec4 a_color; attribute vec3 a_style;
    uniform vec2 u_center; uniform float u_scale; uniform vec2 u_size;
    varying vec2 v_corner; varying vec4 v_color; varying vec3 v_style; varying float v_rpx;
    void main() {
      v_rpx = a_circle.z * u_scale;
      vec2 world = a_circle.xy + a_corner * a_circle.z;
      vec2 p = (world - u_center) * u_scale;
      gl_Position = vec4(p.x / (u_size.x * 0.5), -p.y / (u_size.y * 0.5), 0.0, 1.0);
      if (v_rpx < a_style.z) gl_Position = vec4(2.0, 2.0, 2.0, 1.0);
      v_corner = a_corner; v_color = a_color; v_style = a_style;
    }`;
  const DISC_FS = `
    precision mediump float;
    varying vec2 v_corner; varying vec4 v_color; varying vec3 v_style; varying float v_rpx;
    void main() {
      float d = length(v_corner);
      if (d > 1.0) discard;
      float px = (1.0 - d) * v_rpx;
      float aa = clamp(px + 0.5, 0.0, 1.0);
      float ring = v_style.y * (1.0 - smoothstep(0.9, 1.9, px));
      float fade = clamp((v_rpx - v_style.z) / (v_style.z + 8.0), 0.0, 1.0);
      float fill = v_style.x * fade;
      vec3 c = mix(v_color.rgb, v_color.rgb * 0.62, ring > fill ? 1.0 : 0.0);
      float a = max(fill, ring * fade) * aa;
      gl_FragColor = vec4(c * a, a);
    }`;

  function compile(vs, fs) {
    const make = (type, source) => {
      const shader = gl.createShader(type);
      gl.shaderSource(shader, source);
      gl.compileShader(shader);
      if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(shader));
      return shader;
    };
    const program = gl.createProgram();
    gl.attachShader(program, make(gl.VERTEX_SHADER, vs));
    gl.attachShader(program, make(gl.FRAGMENT_SHADER, fs));
    gl.linkProgram(program);
    if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(program));
    const info = { program, attributes: {}, uniforms: {} };
    for (let i = 0; i < gl.getProgramParameter(program, gl.ACTIVE_ATTRIBUTES); i++) {
      const a = gl.getActiveAttrib(program, i);
      info.attributes[a.name] = gl.getAttribLocation(program, a.name);
    }
    for (let i = 0; i < gl.getProgramParameter(program, gl.ACTIVE_UNIFORMS); i++) {
      const u = gl.getActiveUniform(program, i);
      info.uniforms[u.name] = gl.getUniformLocation(program, u.name);
    }
    return info;
  }

  function attribute(program, name, buffer, size, type, normalized, stride = 0, offset = 0) {
    const location = program.attributes[name];
    if (location === undefined) return;
    gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
    gl.enableVertexAttribArray(location);
    gl.vertexAttribPointer(location, size, type, normalized, stride, offset);
  }

  function initGL() {
    gl = canvas.getContext('webgl', { antialias: true, premultipliedAlpha: true, alpha: true });
    if (!gl) return false;
    programs.points = compile(POINT_VS, POINT_FS);
    programs.discs = compile(DISC_VS, DISC_FS);
    // Points
    const pos = new Float32Array(N * 2);
    const color = new Uint8Array(N * 4);
    for (let i = 0; i < N; i++) {
      pos[2 * i] = X[i];
      pos[2 * i + 1] = Y[i];
      const c = clusterColor[moduleCluster[MOD[i]]];
      const shade = isProject(i) ? mix(c, INK, 0.12) : mix(c, INK, 0.3);
      color.set([shade[0], shade[1], shade[2], 255], 4 * i);
    }
    buffers.pos = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, buffers.pos);
    gl.bufferData(gl.ARRAY_BUFFER, pos, gl.STATIC_DRAW);
    buffers.color = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, buffers.color);
    gl.bufferData(gl.ARRAY_BUFFER, color, gl.STATIC_DRAW);
    buffers.info = gl.createBuffer();
    buffers.infoData = new Uint8Array(N * 4);
    for (let i = 0; i < N; i++) {
      const f = FLAGS[i];
      const style = (isProject(i) ? 1 : 0) | (f & (meta.flags.main | meta.flags.doi | meta.flags.registry) ? 2 : 0);
      buffers.infoData.set([RANK[i], SHAPE[kindName(i)] ?? 0, style, 0], 4 * i);
    }
    // Territories: packages, domains, directories and modules as discs.
    const discs = [];
    for (const c of meta.clusters) {
      if (c.depth === 0) continue;
      const rgb = hexRgb(c.color);
      const project = c.name === meta.project || c.name.startsWith(meta.project + '.');
      if (c.depth === 1) discs.push([c.x, c.y, c.r, project ? hexRgb('#00654f') : INK, project ? 0.05 : 0.018, 0.5, 2]);
      else if (c.depth === 2) discs.push([c.x, c.y, c.r, rgb, 0.12, 0.55, 3]);
      else discs.push([c.x, c.y, c.r, rgb, 0.045, 0.32, 10]);
    }
    for (const m of meta.modules) {
      const rgb = clusterColor[m[7]];
      discs.push([m[3], m[4], m[5], rgb, 0.06, 0.28, 14]);
    }
    territoryCount = discs.length * 6;
    const stride = 2 + 3 + 4 + 3;
    const data = new Float32Array(territoryCount * stride);
    const corners = [[-1, -1], [1, -1], [1, 1], [-1, -1], [1, 1], [-1, 1]];
    let o = 0;
    for (const [x, y, r, rgb, fill, ring, minPx] of discs) {
      for (const [cx, cy] of corners) {
        data.set([cx, cy, x, y, r, rgb[0] / 255, rgb[1] / 255, rgb[2] / 255, 1, fill, ring, minPx], o);
        o += stride;
      }
    }
    buffers.discs = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, buffers.discs);
    gl.bufferData(gl.ARRAY_BUFFER, data, gl.STATIC_DRAW);
    buffers.discStride = stride * 4;
    return true;
  }

  function drawGL() {
    const { w, h, dpr } = view;
    gl.viewport(0, 0, canvas.width, canvas.height);
    gl.clearColor(0, 0, 0, 0);
    gl.clear(gl.COLOR_BUFFER_BIT);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    let p = programs.discs;
    gl.useProgram(p.program);
    gl.uniform2f(p.uniforms.u_center, view.cx, view.cy);
    gl.uniform1f(p.uniforms.u_scale, view.scale);
    gl.uniform2f(p.uniforms.u_size, w, h);
    const s = buffers.discStride;
    attribute(p, 'a_corner', buffers.discs, 2, gl.FLOAT, false, s, 0);
    attribute(p, 'a_circle', buffers.discs, 3, gl.FLOAT, false, s, 8);
    attribute(p, 'a_color', buffers.discs, 4, gl.FLOAT, false, s, 20);
    attribute(p, 'a_style', buffers.discs, 3, gl.FLOAT, false, s, 36);
    gl.drawArrays(gl.TRIANGLES, 0, territoryCount);
    for (const loc of Object.values(p.attributes)) gl.disableVertexAttribArray(loc);

    p = programs.points;
    gl.useProgram(p.program);
    if (infoDirty) {
      gl.bindBuffer(gl.ARRAY_BUFFER, buffers.info);
      gl.bufferData(gl.ARRAY_BUFFER, buffers.infoData, gl.DYNAMIC_DRAW);
      infoDirty = false;
    }
    gl.uniform2f(p.uniforms.u_center, view.cx, view.cy);
    gl.uniform1f(p.uniforms.u_scale, view.scale);
    gl.uniform2f(p.uniforms.u_size, w, h);
    gl.uniform1f(p.uniforms.u_dpr, dpr);
    gl.uniform1f(p.uniforms.u_base, Math.min(9, Math.max(1.8, view.scale * 0.45)));
    attribute(p, 'a_pos', buffers.pos, 2, gl.FLOAT, false);
    attribute(p, 'a_color', buffers.color, 4, gl.UNSIGNED_BYTE, true);
    attribute(p, 'a_info', buffers.info, 4, gl.UNSIGNED_BYTE, true);
    gl.drawArrays(gl.POINTS, 0, N);
    for (const loc of Object.values(p.attributes)) gl.disableVertexAttribArray(loc);
  }

  // ---------------------------------------------------------------- spatial index
  const grid = { x0: 0, y0: 0, cell: 1, cols: 1, rows: 1, start: null, items: null };
  function buildGrid() {
    let x0 = Infinity; let y0 = Infinity; let x1 = -Infinity; let y1 = -Infinity;
    for (let i = 0; i < N; i++) {
      if (X[i] < x0) x0 = X[i]; if (X[i] > x1) x1 = X[i];
      if (Y[i] < y0) y0 = Y[i]; if (Y[i] > y1) y1 = Y[i];
    }
    const cell = Math.max((x1 - x0) / 700, (y1 - y0) / 700, Math.sqrt(((x1 - x0) * (y1 - y0)) / Math.max(1, N / 6)), 1e-6);
    const cols = Math.max(1, Math.ceil((x1 - x0) / cell) + 1);
    const rows = Math.max(1, Math.ceil((y1 - y0) / cell) + 1);
    const counts = new Uint32Array(cols * rows + 1);
    const cellOf = new Uint32Array(N);
    for (let i = 0; i < N; i++) {
      const c = Math.floor((X[i] - x0) / cell) + Math.floor((Y[i] - y0) / cell) * cols;
      cellOf[i] = c;
      counts[c + 1]++;
    }
    for (let c = 0; c < cols * rows; c++) counts[c + 1] += counts[c];
    const fill = counts.slice();
    const items = new Uint32Array(N);
    for (let i = 0; i < N; i++) items[fill[cellOf[i]]++] = i;
    Object.assign(grid, { x0, y0, cell, cols, rows, start: counts, items });
  }
  function query(x0, y0, x1, y1, visit) {
    const c0 = Math.max(0, Math.floor((x0 - grid.x0) / grid.cell));
    const c1 = Math.min(grid.cols - 1, Math.floor((x1 - grid.x0) / grid.cell));
    const r0 = Math.max(0, Math.floor((y0 - grid.y0) / grid.cell));
    const r1 = Math.min(grid.rows - 1, Math.floor((y1 - grid.y0) / grid.cell));
    for (let r = r0; r <= r1; r++) {
      for (let c = c0; c <= c1; c++) {
        const cell = c + r * grid.cols;
        for (let k = grid.start[cell]; k < grid.start[cell + 1]; k++) {
          if (visit(grid.items[k]) === false) return;
        }
      }
    }
  }

  // ---------------------------------------------------------------- camera
  const toScreen = (x, y) => [(x - view.cx) * view.scale + view.w / 2, (y - view.cy) * view.scale + view.h / 2];
  const toWorld = (sx, sy) => [(sx - view.w / 2) / view.scale + view.cx, (sy - view.h / 2) / view.scale + view.cy];
  let animation = null;

  function fitScale(r) { return Math.min(view.w, view.h) / (2.25 * Math.max(r, 1e-3)); }
  function flyTo(x, y, scale, duration = 700) {
    scale = Math.min(MAX_SCALE, scale);
    const from = { cx: view.cx, cy: view.cy, scale: view.scale };
    const reduce = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;
    if (reduce || duration === 0) {
      Object.assign(view, { cx: x, cy: y, scale });
      requestDraw();
      return;
    }
    const t0 = performance.now();
    const ls0 = Math.log(from.scale);
    const ls1 = Math.log(scale);
    const dist = Math.hypot(x - from.cx, y - from.cy) * Math.min(from.scale, scale);
    const lift = Math.min(1.2, dist / Math.max(view.w, view.h)) * 0.9;
    animation = (now) => {
      const t = Math.min(1, (now - t0) / duration);
      const e = t < 0.5 ? 4 * t * t * t : 1 - (-2 * t + 2) ** 3 / 2;
      view.cx = from.cx + (x - from.cx) * e;
      view.cy = from.cy + (y - from.cy) * e;
      view.scale = Math.exp(ls0 + (ls1 - ls0) * e - lift * Math.sin(Math.PI * e));
      dirty = true;
      return t < 1;
    };
    requestDraw();
  }
  function flyToCircle(x, y, r) { flyTo(x, y, fitScale(r)); }
  // Keep targets clear of the declaration panel when it overlays the map.
  function panelOffset() {
    return !panel.hidden && view.w > 700 ? panel.offsetWidth / 2 : 0;
  }
  function flyToNode(node) {
    const scale = Math.min(Math.max(view.scale, 22), 60);
    flyTo(X[node] + panelOffset() / scale, Y[node], scale);
  }
  function fitNodes(nodes) {
    let x0 = Infinity; let y0 = Infinity; let x1 = -Infinity; let y1 = -Infinity;
    for (const n of nodes) {
      x0 = Math.min(x0, X[n]); x1 = Math.max(x1, X[n]); y0 = Math.min(y0, Y[n]); y1 = Math.max(y1, Y[n]);
    }
    if (!isFinite(x0)) return;
    const r = Math.max(4, Math.hypot(x1 - x0, y1 - y0) / 2);
    const offset = panelOffset();
    const scale = Math.min(60, Math.min(view.w - 2 * offset, view.h) / (2.25 * r));
    flyTo((x0 + x1) / 2 + offset / scale, (y0 + y1) / 2, scale);
  }

  // ---------------------------------------------------------------- marks & filters
  function visible(node) {
    const f = FLAGS[node];
    if (!ui.deprecated && (f & meta.flags.deprecated)) return false;
    if (ui.scope === 'library' && !(f & projectFlag)) return false;
    if (ui.scope === 'mathlib' && (f & projectFlag)) return false;
    return ui.kinds.has(kindName(node));
  }
  function refreshMarks() {
    const focus = ui.focus;
    const info = buffers.infoData;
    for (let i = 0; i < N; i++) {
      let m = MARK.normal;
      if (!visible(i)) m = MARK.hidden;
      else if (focus) m = focus.has(i) ? (ui.trace ? MARK.traced : MARK.near) : MARK.dim;
      if (i === ui.selected) m = MARK.selected;
      marks[i] = m;
      if (info) info[4 * i + 3] = m;
    }
    infoDirty = true;
    requestDraw();
  }

  // ---------------------------------------------------------------- overlay drawing
  function curve(ax, ay, bx, by, bend = 0.18) {
    const mx = (ax + bx) / 2; const my = (ay + by) / 2;
    const dx = bx - ax; const dy = by - ay;
    return [mx - dy * bend, my + dx * bend];
  }
  function arrow(ctx, cx, cy, bx, by, size) {
    const angle = Math.atan2(by - cy, bx - cx);
    ctx.beginPath();
    ctx.moveTo(bx, by);
    ctx.lineTo(bx - size * Math.cos(angle - 0.4), by - size * Math.sin(angle - 0.4));
    ctx.lineTo(bx - size * Math.cos(angle + 0.4), by - size * Math.sin(angle + 0.4));
    ctx.closePath();
    ctx.fill();
  }

  function drawGraticule(ctx) {
    const span = Math.max(view.w, view.h) / view.scale;
    const step = 10 ** Math.floor(Math.log10(span / 4));
    const [x0, y0] = toWorld(0, 0);
    const [x1, y1] = toWorld(view.w, view.h);
    ctx.lineWidth = 1;
    ctx.strokeStyle = 'rgba(23,42,51,0.045)';
    ctx.beginPath();
    for (let x = Math.ceil(x0 / step) * step; x < x1; x += step) {
      const [sx] = toScreen(x, 0);
      ctx.moveTo(Math.round(sx) + 0.5, 0); ctx.lineTo(Math.round(sx) + 0.5, view.h);
    }
    for (let y = Math.ceil(y0 / step) * step; y < y1; y += step) {
      const [, sy] = toScreen(0, y);
      ctx.moveTo(0, Math.round(sy) + 0.5); ctx.lineTo(view.w, Math.round(sy) + 0.5);
    }
    ctx.stroke();
  }

  function drawRoutes(ctx) {
    if (!ui.routes || ui.selected >= 0 || ui.focus) return;
    const clusters = meta.clusters;
    let max = 1;
    for (const r of meta.routes) max = Math.max(max, r[2]);
    const overview = fitScale(meta.clusters[0].r);
    const fadeIn = Math.min(1, Math.max(0, 1.4 - 0.55 * Math.log2(view.scale / overview)));
    if (fadeIn <= 0.02) return;
    for (const [a, b, w] of meta.routes) {
      const A = clusters[a]; const B = clusters[b];
      const [ax, ay] = toScreen(A.x, A.y);
      const [bx, by] = toScreen(B.x, B.y);
      const [qx, qy] = curve(ax, ay, bx, by, 0.22);
      const strength = Math.log1p(w) / Math.log1p(max);
      const project = A.name.startsWith(meta.project);
      ctx.strokeStyle = rgba(project ? [0, 101, 79] : hexRgb(A.color).map((v) => v * 0.55), (project ? 0.5 : 0.22) * strength * fadeIn);
      ctx.lineWidth = 0.6 + 4.5 * strength * strength;
      ctx.beginPath();
      ctx.moveTo(ax, ay);
      ctx.quadraticCurveTo(qx, qy, bx, by);
      ctx.stroke();
    }
  }

  function drawEdges(ctx) {
    const lines = [];
    if (ui.trace) {
      for (const [node, parent] of ui.trace.parent) {
        if (parent >= 0) lines.push(ui.trace.direction === 'up' ? [node, parent, ui.trace.kind.get(node)] : [parent, node, ui.trace.kind.get(node)]);
      }
    } else if (ui.selected >= 0 && ui.neighbours) {
      const s = ui.selected;
      for (const [t, k] of ui.neighbours.out) if (ui.edgeOn[k] && marks[t] !== MARK.hidden) lines.push([s, t, k]);
      for (const [t, k] of ui.neighbours.in) if (ui.edgeOn[k] && marks[t] !== MARK.hidden) lines.push([t, s, k]);
    }
    if (!lines.length) return;
    const limit = 2500;
    const shown = lines.length > limit ? lines.slice().sort((a, b) => RANK[b[0]] + RANK[b[1]] - RANK[a[0]] - RANK[a[1]]).slice(0, limit) : lines;
    ctx.save();
    for (let kind = 4; kind >= 0; kind--) {
      const style = EDGE_STYLE[kind];
      ctx.setLineDash(style.dash);
      ctx.strokeStyle = style.color;
      ctx.fillStyle = style.color;
      ctx.globalAlpha = shown.length > 400 ? 0.45 : 0.8;
      ctx.lineWidth = style.width;
      for (const [a, b, k] of shown) {
        if (k !== kind) continue;
        const [ax, ay] = toScreen(X[a], Y[a]);
        const [bx, by] = toScreen(X[b], Y[b]);
        if (Math.max(ax, bx) < -50 || Math.min(ax, bx) > view.w + 50 || Math.max(ay, by) < -50 || Math.min(ay, by) > view.h + 50) continue;
        const [qx, qy] = curve(ax, ay, bx, by);
        ctx.beginPath();
        ctx.moveTo(ax, ay);
        ctx.quadraticCurveTo(qx, qy, bx, by);
        ctx.stroke();
        if (shown.length < 600 && Math.hypot(bx - ax, by - ay) > 24) arrow(ctx, qx, qy, bx, by, 6);
      }
    }
    ctx.restore();
  }

  function labelBox(boxes, x, y, w, h) {
    for (const b of boxes) if (x < b[2] && x + w > b[0] && y < b[3] && y + h > b[1]) return false;
    boxes.push([x, y, x + w, y + h]);
    return true;
  }

  function drawLabels(ctx) {
    const boxes = [];
    const vw = view.w; const vh = view.h;
    // Selected declaration and its neighbourhood first.
    const priority = [];
    if (ui.selected >= 0) priority.push(ui.selected);
    if (ui.hover >= 0 && ui.hover !== ui.selected) priority.push(ui.hover);
    ctx.textBaseline = 'middle';
    for (const node of priority) {
      const [sx, sy] = toScreen(X[node], Y[node]);
      const text = names ? names[node] : '';
      ctx.font = '600 12.5px ui-monospace, SFMono-Regular, Menlo, monospace';
      const w = ctx.measureText(text).width + 10;
      const x = Math.min(vw - w - 4, Math.max(4, sx + 10));
      ctx.fillStyle = 'rgba(253,252,248,0.94)';
      ctx.strokeStyle = 'rgba(23,42,51,0.35)';
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.rect(x, sy - 10, w, 20);
      ctx.fill();
      ctx.stroke();
      ctx.fillStyle = '#172a33';
      ctx.fillText(text, x + 5, sy);
      boxes.push([x, sy - 10, x + w, sy + 10]);
    }
    // Clusters: semantic zoom by apparent radius.
    const clusterLabels = [];
    for (const c of meta.clusters) {
      if (c.depth === 0) continue;
      const R = c.r * view.scale;
      if (R < 34 || R > Math.max(vw, vh) * 1.6) continue;
      const [sx, sy] = toScreen(c.x, c.y);
      if (sx + R < 0 || sx - R > vw || sy + R < 0 || sy - R > vh) continue;
      clusterLabels.push([c, R, sx, sy]);
    }
    clusterLabels.sort((a, b) => a[0].depth - b[0].depth || b[1] - a[1]);
    const nodeLabels = view.scale > 9;
    for (const [c, R, sx, sy] of clusterLabels) {
      let size;
      let font;
      let text = c.label;
      if (c.depth <= 2) {
        size = Math.max(11, Math.min(c.depth === 1 ? 30 : 24, R / 7));
        font = `600 ${size}px Georgia, 'Times New Roman', serif`;
        text = text.toUpperCase().split('').join('\u200a');
      } else {
        size = Math.max(10.5, Math.min(18, R / 8));
        font = `italic ${size}px Georgia, 'Times New Roman', serif`;
      }
      ctx.font = font;
      const w = ctx.measureText(text).width;
      if (w > R * 2.4 && c.depth > 1) continue;
      const top = R > 200 || nodeLabels;
      const y = top ? sy - R + size * 1.2 : sy;
      if (y < -20 || y > vh + 20) continue;
      if (!labelBox(boxes, sx - w / 2 - 3, y - size / 2 - 2, w + 6, size + 4)) continue;
      const rgb = hexRgb(c.color);
      ctx.fillStyle = c.depth === 1 ? '#172a33' : rgba(mix(rgb, INK, 0.62), 0.92);
      ctx.strokeStyle = 'rgba(248,246,239,0.85)';
      ctx.lineWidth = 3;
      ctx.textAlign = 'center';
      ctx.strokeText(text, sx, y);
      ctx.fillText(text, sx, y);
    }
    // Modules.
    if (view.scale > 1.2) {
      ctx.font = 'italic 11px Georgia, serif';
      ctx.textAlign = 'center';
      for (const m of meta.modules) {
        const R = m[5] * view.scale;
        if (R < 30) continue;
        const [sx, sy] = toScreen(m[3], m[4]);
        if (sx + R < 0 || sx - R > vw || sy + R < 0 || sy - R > vh) continue;
        const text = m[0].split('.').slice(-2).join('.');
        const w = ctx.measureText(text).width;
        const y = sy - R - 7;
        if (!labelBox(boxes, sx - w / 2 - 2, y - 7, w + 4, 14)) continue;
        ctx.fillStyle = 'rgba(70,90,97,0.9)';
        ctx.fillText(text, sx, y);
      }
    }
    // Declarations, by importance.
    if (nodeLabels && names) {
      const [x0, y0] = toWorld(0, 0);
      const [x1, y1] = toWorld(vw, vh);
      const candidates = [];
      query(x0, y0, x1, y1, (n) => {
        if (marks[n] === MARK.hidden || marks[n] === MARK.dim) return;
        candidates.push(n);
        if (candidates.length > 20000) return false;
      });
      candidates.sort((a, b) => (marks[b] - marks[a]) || (RANK[b] + (isProject(b) ? 40 : 0)) - (RANK[a] + (isProject(a) ? 40 : 0)));
      ctx.textAlign = 'left';
      ctx.font = '11px ui-monospace, SFMono-Regular, Menlo, monospace';
      let placed = 0;
      for (const n of candidates) {
        if (placed > 220) break;
        const [sx, sy] = toScreen(X[n], Y[n]);
        const text = shortName(names[n]);
        const w = ctx.measureText(text).width;
        if (!labelBox(boxes, sx + 6, sy - 7, w + 2, 14)) continue;
        ctx.strokeStyle = 'rgba(248,246,239,0.9)';
        ctx.lineWidth = 3;
        ctx.strokeText(text, sx + 7, sy);
        ctx.fillStyle = isProject(n) ? '#0b4c3f' : '#33464e';
        ctx.fillText(text, sx + 7, sy);
        placed++;
      }
    }
    ctx.textAlign = 'left';
  }

  function drawHalo(ctx) {
    if (ui.selected < 0) return;
    const [sx, sy] = toScreen(X[ui.selected], Y[ui.selected]);
    ctx.strokeStyle = 'rgba(23,42,51,0.8)';
    ctx.lineWidth = 1.5;
    ctx.setLineDash([3, 3]);
    ctx.beginPath();
    ctx.arc(sx, sy, 13, 0, Math.PI * 2);
    ctx.stroke();
    ctx.setLineDash([]);
  }

  // ---------------------------------------------------------------- frame loop
  let frameRequested = false;
  function requestDraw() {
    dirty = true;
    if (!frameRequested) {
      frameRequested = true;
      requestAnimationFrame(frame);
    }
  }
  function frame(now) {
    frameRequested = false;
    let again = false;
    if (animation) {
      again = animation(now);
      if (!again) animation = null;
    }
    if (dirty) {
      dirty = false;
      if (gl) drawGL();
      const ctx = ctx2d;
      ctx.setTransform(view.dpr, 0, 0, view.dpr, 0, 0);
      ctx.clearRect(0, 0, view.w, view.h);
      drawGraticule(ctx);
      drawRoutes(ctx);
      drawEdges(ctx);
      drawLabels(ctx);
      drawHalo(ctx);
      updateChrome();
    }
    if (again) requestDraw();
  }

  function resize() {
    const rect = stage.getBoundingClientRect();
    view.w = Math.max(1, rect.width);
    view.h = Math.max(1, rect.height);
    view.dpr = Math.min(2, window.devicePixelRatio || 1);
    for (const c of [canvas, overlay]) {
      c.width = Math.round(view.w * view.dpr);
      c.height = Math.round(view.h * view.dpr);
    }
    requestDraw();
  }

  // ---------------------------------------------------------------- chrome on the map
  const where = el('nav', { class: 'kg-where', 'aria-label': 'Current region' });
  const scaleEl = el('div', { class: 'kg-scale', 'aria-hidden': 'true' });
  const tip = el('div', { class: 'kg-tip', hidden: true, role: 'tooltip' });
  let whereKey = '';
  function updateChrome() {
    // The innermost clusters containing the view centre with a radius comparable to the view.
    const trail = [];
    let best = null;
    for (const c of meta.clusters) {
      if (c.depth === 0) continue;
      if (Math.hypot(c.x - view.cx, c.y - view.cy) > c.r) continue;
      if (c.r * view.scale < Math.min(view.w, view.h) * 0.35) continue;
      if (!best || c.depth > best.depth) best = c;
    }
    for (let c = best; c && c.depth > 0; c = meta.clusters[c.parent]) trail.unshift(c);
    const key = trail.map((c) => c.name).join('|');
    if (key !== whereKey) {
      whereKey = key;
      where.replaceChildren(el('button', { type: 'button', onclick: () => fitAll() }, 'Atlas'));
      for (const c of trail) {
        where.append(el('span', { 'aria-hidden': 'true' }, '›'), el('button', { type: 'button', onclick: () => flyToCircle(c.x, c.y, c.r) }, c.label));
      }
    }
    scaleEl.textContent = `${fmt(N)} declarations · zoom ×${view.scale < 10 ? view.scale.toFixed(2) : Math.round(view.scale)}`;
  }

  function fitAll() {
    const root = meta.clusters[0];
    flyTo(root.x, root.y, fitScale(root.r));
  }

  function buildControls() {
    const zoom = (factor) => flyTo(view.cx, view.cy, view.scale * factor, 250);
    const project = meta.clusters.find((c) => c.name === meta.project);
    const controls = el('div', { class: 'kg-controls' },
      el('button', { type: 'button', title: 'Zoom in (+)', 'aria-label': 'Zoom in', onclick: () => zoom(1.8) }, '+'),
      el('button', { type: 'button', title: 'Zoom out (−)', 'aria-label': 'Zoom out', onclick: () => zoom(1 / 1.8) }, '−'),
      el('button', { type: 'button', title: 'Whole atlas (0)', 'aria-label': 'Show the whole atlas', onclick: fitAll }, '⌂'),
      project && el('button', { type: 'button', class: 'kg-wide', title: 'Focus on this library', onclick: () => flyToCircle(project.x, project.y, project.r) }, 'Library'));
    stage.append(where, controls, scaleEl, tip);
  }

  // ---------------------------------------------------------------- interaction
  function pick(sx, sy, radius = 9) {
    const [wx, wy] = toWorld(sx, sy);
    const r = radius / view.scale;
    let best = -1;
    let bestD = Infinity;
    query(wx - r, wy - r, wx + r, wy + r, (n) => {
      if (marks[n] === MARK.hidden) return;
      const d = (X[n] - wx) ** 2 + (Y[n] - wy) ** 2 - (marks[n] >= MARK.near ? r * r * 0.5 : 0);
      if (d < bestD) { bestD = d; best = n; }
    });
    return bestD <= r * r ? best : -1;
  }
  function clusterAt(wx, wy) {
    let best = null;
    for (const c of meta.clusters) {
      if (c.depth === 0) continue;
      if (Math.hypot(c.x - wx, c.y - wy) > c.r) continue;
      const R = c.r * view.scale;
      if (R > Math.min(view.w, view.h) * 0.42) continue;
      if (!best || c.depth < best.depth) best = c;
    }
    return best;
  }

  function installInteraction() {
    const pointers = new Map();
    let drag = null;
    let pinch = null;
    let moved = false;
    stage.addEventListener('pointerdown', (e) => {
      if (e.target !== canvas) return;
      stage.setPointerCapture(e.pointerId);
      pointers.set(e.pointerId, [e.offsetX, e.offsetY]);
      moved = false;
      animation = null;
      if (pointers.size === 1) drag = { x: e.offsetX, y: e.offsetY, cx: view.cx, cy: view.cy };
      if (pointers.size === 2) {
        const [a, b] = [...pointers.values()];
        pinch = { d: Math.hypot(a[0] - b[0], a[1] - b[1]), scale: view.scale, mid: toWorld((a[0] + b[0]) / 2, (a[1] + b[1]) / 2) };
        drag = null;
      }
    });
    stage.addEventListener('pointermove', (e) => {
      const rect = stage.getBoundingClientRect();
      const ox = e.clientX - rect.left; const oy = e.clientY - rect.top;
      if (pointers.has(e.pointerId)) pointers.set(e.pointerId, [ox, oy]);
      if (pinch && pointers.size === 2) {
        const [a, b] = [...pointers.values()];
        const d = Math.hypot(a[0] - b[0], a[1] - b[1]);
        view.scale = Math.max(1e-4, pinch.scale * d / Math.max(1, pinch.d));
        const mx = (a[0] + b[0]) / 2; const my = (a[1] + b[1]) / 2;
        view.cx = pinch.mid[0] - (mx - view.w / 2) / view.scale;
        view.cy = pinch.mid[1] - (my - view.h / 2) / view.scale;
        moved = true;
        requestDraw();
        return;
      }
      if (drag) {
        const dx = ox - drag.x; const dy = oy - drag.y;
        if (Math.abs(dx) + Math.abs(dy) > 3) moved = true;
        if (moved) {
          stage.classList.add('kg-dragging');
          view.cx = drag.cx - dx / view.scale;
          view.cy = drag.cy - dy / view.scale;
          tip.hidden = true;
          requestDraw();
        }
        return;
      }
      const node = pick(ox, oy);
      if (node !== ui.hover) {
        ui.hover = node;
        stage.classList.toggle('kg-pointing', node >= 0);
        showTip(node, ox, oy);
        requestDraw();
      } else if (node >= 0) {
        positionTip(ox, oy);
      }
    });
    const end = (e) => {
      if (!pointers.has(e.pointerId)) return;
      pointers.delete(e.pointerId);
      stage.classList.remove('kg-dragging');
      if (pointers.size < 2) pinch = null;
      if (drag && !moved && e.type === 'pointerup') {
        const rect = stage.getBoundingClientRect();
        const ox = e.clientX - rect.left; const oy = e.clientY - rect.top;
        const node = pick(ox, oy);
        if (node >= 0) select(node);
        else {
          const [wx, wy] = toWorld(ox, oy);
          const c = clusterAt(wx, wy);
          if (c && ui.selected < 0 && !ui.focus) flyToCircle(c.x, c.y, c.r);
          else clearSelection();
        }
      }
      drag = pointers.size === 1 ? { x: [...pointers.values()][0][0], y: [...pointers.values()][0][1], cx: view.cx, cy: view.cy } : null;
    };
    stage.addEventListener('pointerup', end);
    stage.addEventListener('pointercancel', end);
    stage.addEventListener('pointerleave', () => { if (ui.hover >= 0) { ui.hover = -1; tip.hidden = true; requestDraw(); } });
    stage.addEventListener('wheel', (e) => {
      e.preventDefault();
      animation = null;
      const rect = stage.getBoundingClientRect();
      const ox = e.clientX - rect.left; const oy = e.clientY - rect.top;
      const [wx, wy] = toWorld(ox, oy);
      const delta = e.deltaMode === 1 ? e.deltaY * 16 : e.deltaY;
      view.scale = Math.min(MAX_SCALE, Math.max(1e-4, view.scale * Math.exp(-delta * 0.0018)));
      view.cx = wx - (ox - view.w / 2) / view.scale;
      view.cy = wy - (oy - view.h / 2) / view.scale;
      requestDraw();
    }, { passive: false });
    stage.addEventListener('dblclick', (e) => {
      const rect = stage.getBoundingClientRect();
      const [wx, wy] = toWorld(e.clientX - rect.left, e.clientY - rect.top);
      flyTo(wx, wy, view.scale * 2.5, 350);
    });
    window.addEventListener('keydown', (e) => {
      const typing = /^(INPUT|TEXTAREA|SELECT)$/.test(document.activeElement && document.activeElement.tagName);
      if (e.key === '/' && !typing) { e.preventDefault(); searchInput.focus(); return; }
      if (e.key === 'Escape') { if (typing) document.activeElement.blur(); clearSelection(); return; }
      if (typing || e.altKey || e.ctrlKey || e.metaKey) return;
      const step = 120 / view.scale;
      const actions = {
        '+': () => flyTo(view.cx, view.cy, view.scale * 1.6, 200), '=': () => flyTo(view.cx, view.cy, view.scale * 1.6, 200),
        '-': () => flyTo(view.cx, view.cy, view.scale / 1.6, 200), '0': fitAll,
        ArrowLeft: () => flyTo(view.cx - step, view.cy, view.scale, 150), ArrowRight: () => flyTo(view.cx + step, view.cy, view.scale, 150),
        ArrowUp: () => flyTo(view.cx, view.cy - step, view.scale, 150), ArrowDown: () => flyTo(view.cx, view.cy + step, view.scale, 150),
      };
      if (actions[e.key]) { e.preventDefault(); actions[e.key](); }
    });
    new ResizeObserver(resize).observe(stage);
  }

  function showTip(node, x, y) {
    if (node < 0 || !names) { tip.hidden = true; return; }
    tip.replaceChildren(el('code', {}, names[node]), el('small', {}, `${kindName(node)} · ${moduleName(node)}`));
    tip.hidden = false;
    positionTip(x, y);
  }
  function positionTip(x, y) {
    const w = tip.offsetWidth; const h = tip.offsetHeight;
    tip.style.left = `${Math.min(view.w - w - 8, x + 14)}px`;
    tip.style.top = `${Math.max(8, Math.min(view.h - h - 8, y + 14))}px`;
  }

  // ---------------------------------------------------------------- selection
  let selectionToken = 0;
  async function select(node, { fly = false, push = true } = {}) {
    const token = ++selectionToken;
    ui.selected = node;
    ui.trace = null;
    ui.neighbours = null;
    ui.focus = new Set([node]);
    refreshMarks();
    panel.hidden = false;
    panel.replaceChildren(el('p', { class: 'kg-note' }, 'Loading…'));
    if (fly) flyToNode(node);
    if (push && names) history.replaceState(null, '', `#d=${encodeURIComponent(names[node])}`);
    let detail;
    let adjacency;
    try {
      [detail, adjacency] = await Promise.all([details(node), edges(node)]);
    } catch (error) {
      if (token === selectionToken) panel.replaceChildren(el('p', {}, 'The declaration data could not be loaded.'));
      return;
    }
    if (token !== selectionToken) return;
    const pairs = (list) => Array.from(list.targets, (t, i) => [t, list.kinds[i]]);
    ui.neighbours = { out: pairs(adjacency.out), in: pairs(adjacency.in) };
    ui.focus = new Set([node, ...adjacency.out.targets, ...adjacency.in.targets]);
    refreshMarks();
    renderPanel(node, detail || {}, ui.neighbours);
  }

  function clearSelection() {
    selectionToken++;
    ui.selected = -1;
    ui.neighbours = null;
    ui.trace = null;
    ui.focus = null;
    panel.hidden = true;
    if (location.hash) history.replaceState(null, '', location.pathname + location.search);
    refreshMarks();
  }

  async function trace(node, direction, depthLimit, statusNode) {
    const limit = 2000;
    const parent = new Map([[node, -1]]);
    const kind = new Map([[node, 0]]);
    let frontier = [node];
    let depth = 0;
    const token = selectionToken;
    while (frontier.length && depth < depthLimit && parent.size < limit) {
      const lists = await Promise.all(frontier.map((n) => edges(n)));
      if (token !== selectionToken) return;
      const next = [];
      lists.forEach((adj, i) => {
        const list = direction === 'up' ? adj.out : adj.in;
        for (let j = 0; j < list.targets.length && parent.size < limit; j++) {
          const t = list.targets[j];
          const k = list.kinds[j];
          if (!ui.edgeOn[k] || !meta.edge_kinds[k].verified || parent.has(t) || marks[t] === MARK.hidden) continue;
          parent.set(t, frontier[i]);
          kind.set(t, k);
          next.push(t);
        }
      });
      frontier = next;
      depth++;
      statusNode.textContent = `${fmt(parent.size - 1)} declarations, depth ${depth}…`;
    }
    ui.trace = { root: node, direction, parent, kind };
    ui.focus = new Set(parent.keys());
    refreshMarks();
    const capped = parent.size >= limit ? ` (first ${fmt(limit)})` : '';
    statusNode.textContent = `${fmt(parent.size - 1)} ${direction === 'up' ? 'foundations' : 'consequences'} within depth ${depth}${capped}.`;
    fitNodes(parent.keys());
  }

  // ---------------------------------------------------------------- panel
  function depList(title, items, kindIndex, open) {
    const style = EDGE_STYLE[kindIndex];
    const ek = meta.edge_kinds[kindIndex];
    const head = el('div', { class: 'kg-dep-head' },
      el('span', {}, el('span', { class: 'kg-key', style: `border-top-style:${style.dash.length ? 'dashed' : 'solid'};border-color:${style.color}` }), title),
      el('span', { class: 'kg-count' }, fmt(items.length)));
    if (!items.length) return null;
    const sorted = items.slice().sort((a, b) => (isProject(b) - isProject(a)) || RANK[b] - RANK[a]);
    const list = el('ul', { class: 'kg-deps' });
    const render = (count) => {
      list.replaceChildren(...sorted.slice(0, count).map((n) => el('li', {}, el('button', {
        type: 'button',
        title: `${names[n]} (${kindName(n)})`,
        onclick: () => select(n, { fly: true }),
        onmouseenter: () => { ui.hover = n; requestDraw(); },
        onmouseleave: () => { ui.hover = -1; requestDraw(); },
      }, names[n], el('i', {}, kindName(n))))));
      if (sorted.length > count) {
        list.append(el('li', {}, el('button', { type: 'button', class: 'kg-more', onclick: () => render(count + 60) }, `Show ${fmt(Math.min(60, sorted.length - count))} more…`)));
      }
    };
    render(open ? 25 : 12);
    return el('div', { title: ek.verified ? 'Formally verified: read from the kernel-checked term' : 'Inferred relationship (not kernel-checked)' }, head, list);
  }

  function sourceBlock(node, detail) {
    const module = moduleName(node);
    const pkg = meta.packages[meta.modules[MOD[node]][6]];
    const range = detail.r;
    const path = modulePath(module);
    const box = el('div');
    const links = el('div', { class: 'kg-links' });
    if (pkg && pkg.blob && range) links.append(el('a', { href: `${pkg.blob}${path}#L${range[0]}-L${range[1]}`, rel: 'noopener' }, 'Source at the pinned commit'));
    const docsBase = isProject(node) ? meta.docs.project : (pkg && pkg.name === 'mathlib' ? meta.docs.external : null);
    if (docsBase) links.append(el('a', { href: `${docsBase}${module.replace(/\./g, '/')}.html#${anchor(detail.lean || names[node])}`, rel: 'noopener' }, 'API documentation'));
    box.append(links);
    if (detail.src) {
      box.append(leanCode(detail.src));
    } else if (pkg && pkg.raw && range) {
      const button = el('button', { type: 'button', class: 'kg-btn' }, 'Show Lean source and proof');
      button.addEventListener('click', async () => {
        button.disabled = true;
        button.textContent = 'Loading source…';
        try {
          const url = pkg.raw + path;
          if (!sourceCache.has(url)) sourceCache.set(url, fetch(url).then((r) => { if (!r.ok) throw new Error(); return r.text(); }));
          const lines = (await sourceCache.get(url)).split('\n');
          button.replaceWith(leanCode(lines.slice(range[0] - 1, range[1]).join('\n')));
        } catch (error) {
          button.textContent = 'The source could not be loaded; use the link above.';
        }
      });
      box.append(button);
    }
    return box;
  }

  function renderPanel(node, detail, adjacency) {
    const name = names[node];
    const kind = kindName(node);
    const f = FLAGS[node];
    const reg = detail.reg;
    const parts = [];
    parts.push(el('button', { type: 'button', class: 'kg-btn kg-close', 'aria-label': 'Close details', onclick: clearSelection }, '×'));
    const badges = el('div', { class: 'kg-badges' }, el('span', { class: 'kg-badge' }, kind));
    const axioms = detail.ax || [];
    if (axioms.includes('sorryAx')) badges.append(el('span', { class: 'kg-badge kg-warning' }, 'Uses sorry'));
    else badges.append(el('span', { class: 'kg-badge kg-verified', title: 'Accepted by the Lean kernel when the library was built' }, 'Kernel-checked'));
    if (f & meta.flags.main) badges.append(el('span', { class: 'kg-badge kg-star' }, 'Main result'));
    if (reg) badges.append(el('span', { class: 'kg-badge kg-star' }, 'Citable result'));
    if (f & meta.flags.deprecated) badges.append(el('span', { class: 'kg-badge kg-warning' }, 'Deprecated'));
    if (f & meta.flags.private) badges.append(el('span', { class: 'kg-badge' }, 'Private'));
    parts.push(badges);
    parts.push(el('h2', {}, reg ? reg.title : el('code', {}, name)));
    if (reg) parts.push(el('p', {}, el('code', {}, name)));
    const mod = moduleName(node);
    const pkg = meta.packages[meta.modules[MOD[node]][6]];
    parts.push(el('p', { class: 'kg-module' }, el('button', {
      type: 'button',
      title: 'Show this module on the map',
      onclick: () => { const m = meta.modules[MOD[node]]; flyToCircle(m[3], m[4], m[5]); },
    }, mod), pkg ? ` · ${pkg.name}` : ''));

    const informal = reg ? reg.statement : detail.doc;
    if (informal) parts.push(prose(informal));
    if (reg && detail.doc && detail.doc !== reg.statement) {
      parts.push(el('details', {}, el('summary', {}, 'Lean docstring'), prose(detail.doc)));
    }

    if (detail.sig) {
      parts.push(el('h3', {}, 'Formal statement'));
      const sig = leanCode(detail.sig);
      sig.classList.add('kg-wrap');
      parts.push(sig);
    }
    const hyp = (detail.hyp || []).filter((h) => h[0] === 'hypothesis');
    const params = (detail.hyp || []).filter((h) => h[0] !== 'hypothesis');
    if (hyp.length || detail.concl) {
      parts.push(el('h3', {}, 'Assumptions and conclusion'));
      if (hyp.length) parts.push(el('ul', { class: 'kg-hyp' }, hyp.map(([, n, t]) => el('li', {}, el('b', {}, n), el('code', {}, t)))));
      else parts.push(el('p', { class: 'kg-note' }, 'No hypotheses beyond the typed parameters.'));
      if (params.length) {
        parts.push(el('details', {}, el('summary', {}, `${params.length} parameters and instances`),
          el('ul', { class: 'kg-hyp' }, params.map(([role, n, t]) => el('li', {}, el('b', {}, n), el('code', {}, `${t}${role === 'instance' ? '  (instance)' : ''}`))))));
      }
      if (detail.concl) parts.push(el('p', {}, el('strong', {}, 'Conclusion. '), el('code', {}, detail.concl)));
    }

    // Provenance and permanent identification.
    const kv = el('dl', { class: 'kg-kv' });
    const row = (k, ...v) => kv.append(el('dt', {}, k), el('dd', {}, ...v));
    const prov = detail.prov;
    if (prov) {
      if (prov.kind === 'cite') {
        const src = meta.sources[prov.key];
        row('Literature', src ? el('a', { href: src.url, rel: 'noopener' }, `${src.authors} (${src.year})`) : prov.key,
          src ? el('div', {}, el('em', {}, src.title)) : null);
        if (prov.locator) row('Locator', prov.locator);
        if (prov.relation) row('Relation', prov.relation);
      } else {
        row('Provenance', prov.kind === 'original' ? 'Tagged original contribution' : prov.kind === 'folklore' ? 'Standard (folklore) result' : prov.kind);
      }
      if (prov.note) row('Note', prov.note);
    }
    if (detail.tax) {
      const t = detail.tax;
      row('Classification', [t.problem, t.algorithm, t.mode].filter(Boolean).join(' · ') + (t.rate ? ` · ${t.rate}` : ''));
    }
    if (axioms.length) row('Axioms', axioms.join(', '));
    if (meta.source_commit && isProject(node)) row('Snapshot', el('code', {}, meta.source_commit.slice(0, 12)));
    if (kv.childNodes.length) parts.push(el('h3', {}, 'Provenance'), kv);

    if (reg) {
      parts.push(el('h3', {}, 'Permanent identifier and citation'));
      const id = el('dl', { class: 'kg-kv' });
      const add = (k, ...v) => id.append(el('dt', {}, k), el('dd', {}, ...v));
      add('Result ID', el('code', {}, reg.id));
      add('Version', `v${reg.version} · ${reg.lifecycle} · ${reg.status}`);
      add('URN', el('code', {}, reg.urn));
      if (reg.doi) add('DOI', el('a', { href: `https://doi.org/${reg.doi}`, rel: 'noopener' }, reg.doi), reg.doi_version !== reg.version ? ` (v${reg.doi_version})` : '');
      if (reg.concept_doi) add('All versions', el('a', { href: `https://doi.org/${reg.concept_doi}`, rel: 'noopener' }, reg.concept_doi));
      add('Novelty', reg.confidence.replace(/_/g, ' '));
      add('Introduced', reg.introduced);
      parts.push(id);
      const links = el('div', { class: 'kg-links' });
      if (meta.docs.registry !== null && meta.docs.registry !== undefined) {
        links.append(el('a', { href: meta.docs.registry + reg.page }, 'Registry entry'));
      }
      if (reg.record_url) links.append(el('a', { href: reg.record_url, rel: 'noopener' }, 'Archived record'));
      parts.push(links);
      if (reg.bib && meta.docs.registry !== null && meta.docs.registry !== undefined) {
        const holder = el('div', { class: 'kg-cite' });
        fetch(meta.docs.registry + reg.bib).then((r) => (r.ok ? r.text() : Promise.reject())).then((bib) => {
          const pre = el('pre', { class: 'kg-wrap' }, bib.trim());
          const copy = el('button', { type: 'button', class: 'kg-btn kg-copy' }, 'Copy');
          copy.addEventListener('click', () => navigator.clipboard && navigator.clipboard.writeText(bib).then(() => { copy.textContent = 'Copied'; }));
          holder.append(pre, copy);
        }).catch(() => {});
        parts.push(holder);
      }
    }

    parts.push(el('h3', {}, 'Lean source and proof'));
    parts.push(sourceBlock(node, detail));

    // Dependency exploration.
    parts.push(el('h3', {}, 'Dependencies'));
    const traceStatus = el('span', { class: 'kg-note', role: 'status' });
    const depth = el('select', { 'aria-label': 'Trace depth' }, [1, 2, 3, 5, 8].map((d) => el('option', { value: d, selected: d === 3 }, `depth ${d}`)));
    parts.push(el('div', { class: 'kg-trace' },
      el('button', { type: 'button', class: 'kg-btn', onclick: () => trace(node, 'up', +depth.value, traceStatus) }, 'Trace foundations'),
      el('button', { type: 'button', class: 'kg-btn', onclick: () => trace(node, 'down', +depth.value, traceStatus) }, 'Trace consequences'),
      depth));
    parts.push(traceStatus);
    const by = (list, kinds) => list.filter(([, k]) => kinds.includes(k)).map(([t]) => t);
    const lists = [
      depList('Statement uses', by(adjacency.out, [0]), 0, true),
      depList(kind === 'theorem' ? 'Proof uses' : 'Definition uses', by(adjacency.out, [1]), 1, true),
      depList('Used in statements of', by(adjacency.in, [0]), 0, false),
      depList('Used in proofs of', by(adjacency.in, [1]), 1, false),
    ].filter(Boolean);
    if (!lists.length) parts.push(el('p', { class: 'kg-note' }, 'No dependencies within the graph.'));
    parts.push(...lists);
    const inferred = [...adjacency.out, ...adjacency.in].filter(([, k]) => !meta.edge_kinds[k].verified);
    if (inferred.length) {
      parts.push(el('h3', {}, 'Conceptual relationships (inferred)'));
      parts.push(el('p', { class: 'kg-note' }, 'Heuristic links from documentation, literature sources and namespaces. They are not checked by Lean.'));
      for (const k of [2, 3, 4]) {
        const items = [...new Set(inferred.filter(([, kk]) => kk === k).map(([t]) => t))];
        const block = depList(meta.edge_kinds[k].label, items, k, true);
        if (block) parts.push(block);
      }
    }
    panel.replaceChildren(...parts);
    panel.scrollTop = 0;
  }

  // ---------------------------------------------------------------- side bar
  let searchInput;
  let resultsList;
  let resultNodes = [];
  let activeResult = -1;

  function search(text) {
    const q = text.trim().toLowerCase();
    resultNodes = [];
    activeResult = -1;
    if (!q || !lower) { renderResults(); return; }
    const scored = [];
    for (let i = 0; i < N; i++) {
      const s = lower[i];
      const at = s.indexOf(q);
      if (at < 0 || marks[i] === MARK.hidden) continue;
      const lastDot = s.lastIndexOf('.');
      let score = 0;
      if (s === q) score = 1000;
      else if (at === lastDot + 1) score = s.length === lastDot + 1 + q.length ? 900 : 600;
      else if (at === 0) score = 500;
      else if (s[at - 1] === '.' || s[at - 1] === '_') score = 350;
      else score = 100;
      score += RANK[i] / 4 + (FLAGS[i] & projectFlag ? 60 : 0) - s.length / 8;
      scored.push([score, i]);
      if (scored.length > 40000) break;
    }
    scored.sort((a, b) => b[0] - a[0]);
    resultNodes = scored.slice(0, 40).map((x) => x[1]);
    renderResults(scored.length);
  }
  function renderResults(total = 0) {
    resultsList.replaceChildren(...resultNodes.map((n, i) => el('li', {
      role: 'option',
      id: `kg-r${i}`,
      'aria-selected': i === activeResult ? 'true' : 'false',
      onclick: () => select(n, { fly: true }),
    }, el('code', {}, names[n]), el('small', {}, `${kindName(n)} · ${moduleName(n)}`))));
    searchInput.setAttribute('aria-activedescendant', activeResult >= 0 ? `kg-r${activeResult}` : '');
    if (total > resultNodes.length) resultsList.append(el('li', { class: 'kg-note', 'aria-disabled': 'true' }, `${fmt(total)} matches; refine the search.`));
  }

  function buildSide() {
    const lib = meta.clusters.find((c) => c.name === meta.project);
    const libCount = meta.modules.filter((m) => m[0] === meta.project || m[0].startsWith(meta.project + '.')).reduce((s, m) => s + m[2], 0);
    searchInput = el('input', {
      type: 'search', placeholder: 'Search declarations (press /)', 'aria-label': 'Search declarations',
      role: 'combobox', 'aria-controls': 'kg-results', 'aria-expanded': 'true', autocomplete: 'off', spellcheck: 'false',
    });
    resultsList = el('ul', { class: 'kg-results', id: 'kg-results', role: 'listbox', 'aria-label': 'Search results' });
    let timer = null;
    searchInput.addEventListener('input', () => { clearTimeout(timer); timer = setTimeout(() => search(searchInput.value), 90); });
    searchInput.addEventListener('keydown', (e) => {
      if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
        e.preventDefault();
        activeResult = Math.max(0, Math.min(resultNodes.length - 1, activeResult + (e.key === 'ArrowDown' ? 1 : -1)));
        renderResults();
        const li = resultsList.children[activeResult];
        if (li) li.scrollIntoView({ block: 'nearest' });
      } else if (e.key === 'Enter' && resultNodes.length) {
        select(resultNodes[Math.max(0, activeResult)], { fly: true });
      }
    });

    // Atlas index: packages and their domains.
    const atlas = el('ul', { class: 'kg-atlas' });
    const counts = new Map();
    for (const m of meta.modules) {
      for (let c = m[7]; c >= 0; c = meta.clusters[c].parent) counts.set(c, (counts.get(c) || 0) + m[2]);
    }
    meta.clusters.forEach((c, i) => {
      if (c.depth !== 1) return;
      const children = meta.clusters.map((d, j) => [d, j]).filter(([d]) => d.parent === i && d.depth === 2).sort((a, b) => (counts.get(b[1]) || 0) - (counts.get(a[1]) || 0));
      atlas.append(el('li', {}, el('button', { type: 'button', class: 'kg-pkg', onclick: () => flyToCircle(c.x, c.y, c.r) },
        el('span', { class: 'kg-swatch', style: `background:${c.color}` }), c.label, el('small', {}, fmt(counts.get(i) || 0)))));
      for (const [d, j] of children) {
        atlas.append(el('li', {}, el('button', { type: 'button', onclick: () => flyToCircle(d.x, d.y, d.r) },
          el('span', { class: 'kg-swatch', style: `background:${d.color}` }), d.label, el('small', {}, fmt(counts.get(j) || 0)))));
      }
    });

    const topics = el('ul', { class: 'kg-atlas kg-topics' }, meta.topics.filter((t) => t.nodes.length).map((t) => el('li', {}, el('button', {
      type: 'button', title: t.summary,
      onclick: () => {
        clearSelection();
        ui.focus = new Set(t.nodes);
        refreshMarks();
        fitNodes(t.nodes);
        resultNodes = t.nodes.slice();
        activeResult = -1;
        renderResults();
      },
    }, t.title, el('small', {}, fmt(t.nodes.length))))));

    const scope = el('div', { class: 'kg-filter', role: 'radiogroup', 'aria-label': 'Scope' },
      [['all', 'Everything'], ['library', 'This library'], ['mathlib', 'Dependencies']].map(([v, l]) => el('label', {},
        el('input', { type: 'radio', name: 'kg-scope', value: v, checked: v === ui.scope, onchange: () => { ui.scope = v; refreshMarks(); search(searchInput.value); } }), l)));
    const kinds = el('div', { class: 'kg-filter' }, KIND_GROUPS.map(([l, ks]) => el('label', {},
      el('input', { type: 'checkbox', checked: true, onchange: (e) => { for (const k of ks) { if (e.target.checked) ui.kinds.add(k); else ui.kinds.delete(k); } refreshMarks(); } }), l)));
    const extra = el('div', { class: 'kg-filter' },
      el('label', {}, el('input', { type: 'checkbox', onchange: (e) => { ui.deprecated = e.target.checked; refreshMarks(); } }), 'Deprecated'),
      el('label', {}, el('input', { type: 'checkbox', checked: true, onchange: (e) => { ui.routes = e.target.checked; requestDraw(); } }), 'Domain routes'));

    const legend = el('div', { class: 'kg-legend' }, meta.edge_kinds.map((k, i) => {
      const style = EDGE_STYLE[i];
      const svg = `<svg width="34" height="10" aria-hidden="true"><path d="M1 5 Q17 -1 33 5" fill="none" stroke="${style.color}" stroke-width="2" stroke-dasharray="${style.dash.join(' ')}"/></svg>`;
      const sample = el('span');
      sample.innerHTML = svg;
      return el('label', { title: k.verified ? 'Formally verified' : 'Inferred, not kernel-checked' },
        el('input', { type: 'checkbox', checked: ui.edgeOn[i], onchange: (e) => { ui.edgeOn[i] = e.target.checked; requestDraw(); } }),
        sample, el('span', {}, `${k.label}${k.verified ? '' : ' (inferred)'}`, el('br'), el('small', { class: 'kg-count' }, `${fmt(k.count)} edges`)));
    }));
    const shapes = el('div', { class: 'kg-shapes' }, [
      ['●', 'Theorem'], ['■', 'Definition'], ['◆', 'Type or class'], ['◎', 'Instance'], ['▲', 'Axiom'], ['◉', 'Citable result'],
    ].map(([s, l]) => el('span', {}, el('b', { 'aria-hidden': 'true' }, s), l)));

    const commit = meta.source_commit;
    const mathlib = meta.packages.find((p) => p.name === 'mathlib');
    side.replaceChildren(
      el('h1', {}, 'Knowledge graph'),
      el('p', { class: 'kg-lede' }, `${fmt(N)} declarations of ${lib ? lib.label : 'the library'} (${fmt(libCount)}) and its pinned dependencies, with every dependency read from Lean's compiled environment.`),
      el('div', { class: 'kg-search' }, searchInput, resultsList),
      el('details', { open: true }, el('summary', {}, 'Atlas'), atlas),
      meta.topics.length ? el('details', {}, el('summary', {}, 'Curated topics'), topics) : null,
      el('details', { open: true }, el('summary', {}, 'Show'), scope, kinds, extra),
      el('details', { open: true }, el('summary', {}, 'Relations'), legend,
        el('p', { class: 'kg-note' }, 'Solid curves are dependencies read from kernel-checked Lean terms. Dashed curves are inferred conceptual relationships and are never counted as verified.')),
      el('details', {}, el('summary', {}, 'Symbols'), shapes),
      el('p', { class: 'kg-meta' },
        commit ? ['Snapshot ', el('a', { href: `https://github.com/${meta.repository}/tree/${commit}`, rel: 'noopener' }, commit.slice(0, 10))] : 'Local snapshot',
        meta.lean ? ` · Lean ${meta.lean}` : '',
        mathlib && mathlib.rev ? [' · mathlib ', el('a', { href: `https://github.com/leanprover-community/mathlib4/tree/${mathlib.rev}`, rel: 'noopener' }, mathlib.rev.slice(0, 10))] : ''),
    );
  }

  // ---------------------------------------------------------------- start
  function setStatus(text) { statusEl.textContent = text; }

  async function start() {
    try {
      meta = await fetchJSON('meta.json');
    } catch (error) {
      setStatus('The knowledge graph data is not available.');
      return;
    }
    N = meta.count;
    projectFlag = meta.flags.project;
    for (const c of meta.clusters) clusterColor.push(hexRgb(c.color));
    for (const m of meta.modules) moduleCluster.push(m[7]);
    // The map fills the window below the site header, whose height depends on the width.
    document.body.classList.add('kg-page');
    const fitHeight = () => {
      const top = host.getBoundingClientRect().top + window.scrollY;
      host.style.setProperty('--kg-top', `${Math.round(top)}px`);
    };
    fitHeight();
    window.addEventListener('resize', fitHeight);
    setStatus(`Loading ${fmt(N)} declarations…`);
    const buffer = await fetchBuffer('nodes.bin');
    const mb = meta.module_index_bytes;
    X = new Float32Array(buffer, 0, N);
    Y = new Float32Array(buffer, 4 * N, N);
    MOD = mb === 2 ? new Uint16Array(buffer, 8 * N, N) : new Uint32Array(buffer, 8 * N, N);
    moduleOf = MOD;
    const o = 8 * N + mb * N;
    KIND = new Uint8Array(buffer, o, N);
    FLAGS = new Uint8Array(buffer, o + N, N);
    RANK = new Uint8Array(buffer, o + 2 * N, N);
    marks = new Uint8Array(N);
    buildGrid();
    resize();
    let webgl = false;
    try { webgl = initGL(); } catch (error) { webgl = false; }
    if (!webgl) {
      setStatus('WebGL is unavailable: search and the declaration panel still work.');
      canvas.hidden = true;
    } else {
      setStatus('');
    }
    buildControls();
    installInteraction();
    refreshMarks();
    const root = meta.clusters[0];
    Object.assign(view, { cx: root.x, cy: root.y, scale: fitScale(root.r) });
    buildSide();
    requestDraw();
    const text = await fetch(DATA + 'names.txt').then((r) => r.text());
    names = text.split('\n');
    if (names.length > N) names.length = N;
    lower = names.map((s) => s.toLowerCase());
    requestDraw();
    const hash = new URLSearchParams(location.hash.slice(1));
    const wanted = hash.get('d');
    if (wanted) {
      const node = names.indexOf(wanted);
      if (node >= 0) select(node, { fly: true, push: false });
    }
    const q = new URLSearchParams(location.search).get('q');
    if (q) { searchInput.value = q; search(q); }
  }

  start().catch((error) => {
    setStatus('The knowledge graph could not be started.');
    if (window.console) console.error(error);
  });
})();
