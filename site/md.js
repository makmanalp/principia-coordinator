// A small markdown + math renderer that builds DOM nodes (never innerHTML): paragraphs, headings, lists, fenced code,
// `code`, **bold**, *italic*, [links](https://…), bare URLs, and $…$ / $$…$$ / \(…\) / \[…\] math, typeset by the vendored
// KaTeX, which is loaded only when a page shows math. Words to highlight are wrapped in <mark>.

const INLINE = /(\$\$[^$]+?\$\$|\\\[[\s\S]+?\\\]|\\\([\s\S]+?\\\)|\$(?=\S)[^$\n]{1,400}?(?<=\S)\$|`[^`\n]+`|\[[^\]\n]+\]\(https?:\/\/[^\s)]+\)|https?:\/\/[^\s<>()\]]+[^\s<>()\].,;:!?'"]|\*\*[^*\n]+\*\*|\*[^*\s][^*\n]*\*)/g;
let katex = null;
const pending = new Set();

function hl(text, re) {
  if (!re) return [document.createTextNode(text)];
  const out = [];
  let last = 0;
  for (const m of text.matchAll(re)) {
    if (m.index > last) out.push(document.createTextNode(text.slice(last, m.index)));
    const mk = document.createElement("mark");
    mk.textContent = m[0];
    out.push(mk);
    last = m.index + m[0].length;
  }
  if (last < text.length) out.push(document.createTextNode(text.slice(last)));
  return out;
}

/** A regex for the query's words (whole words; `w*` as a prefix), or null. Accents and case are ignored loosely. */
export function wordsRegex(words) {
  const parts = (words || []).map((w) => {
    const prefix = w.endsWith("*");
    const base = w.replace(/\*$/, "").replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
    return base.length < 2 ? null : `${base}${prefix ? "[\\p{L}\\p{N}]*" : "(?:s|es|ed|ing|al|ity|ities)?"}`;
  }).filter(Boolean);
  return parts.length ? new RegExp(`(?<![\\p{L}\\p{N}])(?:${parts.join("|")})(?![\\p{L}\\p{N}])`, "giu") : null;
}

function math(tex, display) {
  const span = document.createElement("span");
  span.className = display ? "math display" : "math";
  span.textContent = tex;
  span.dataset.tex = tex;
  pending.add(span);
  return span;
}

function inline(text, re) {
  const out = [];
  let last = 0;
  for (const m of text.matchAll(INLINE)) {
    if (m.index > last) out.push(...hl(text.slice(last, m.index), re));
    const t = m[0];
    if (t.startsWith("$$")) out.push(math(t.slice(2, -2), true));
    else if (t.startsWith("\\[")) out.push(math(t.slice(2, -2), true));
    else if (t.startsWith("\\(")) out.push(math(t.slice(2, -2), false));
    else if (t.startsWith("$")) out.push(math(t.slice(1, -1), false));
    else if (t.startsWith("`")) { const c = document.createElement("code"); c.append(...hl(t.slice(1, -1), re)); out.push(c); }
    else if (t.startsWith("[")) {
      const k = t.indexOf("](");
      out.push(link(t.slice(k + 2, -1), inline(t.slice(1, k), re)));
    } else if (/^https?:/.test(t)) out.push(link(t, [document.createTextNode(t)]));
    else if (t.startsWith("**")) { const b = document.createElement("strong"); b.append(...inline(t.slice(2, -2), re)); out.push(b); }
    else { const i = document.createElement("em"); i.append(...inline(t.slice(1, -1), re)); out.push(i); }
    last = m.index + t.length;
  }
  if (last < text.length) out.push(...hl(text.slice(last), re));
  return out;
}

function link(href, kids) {
  const a = document.createElement("a");
  a.href = href;
  a.target = "_blank";
  a.rel = "noopener noreferrer";
  a.append(...kids);
  return a;
}

/** Markdown text -> a <div class="rich">. `opts.words`: words to highlight; `opts.inline`: no block structure. */
export function render(text, opts = {}) {
  const re = wordsRegex(opts.words);
  const root = document.createElement(opts.inline ? "span" : "div");
  root.className = "rich";
  if (opts.inline) { root.append(...inline(text, re)); typeset(); return root; }
  const lines = String(text || "").replace(/\r\n?/g, "\n").split("\n");
  let para = [], list = null;
  const flush = () => {
    if (para.length) { const p = document.createElement("p"); p.append(...inline(para.join(" "), re)); root.append(p); }
    para = [];
  };
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (/^```/.test(line)) {
      flush(); list = null;
      const code = [];
      while (++i < lines.length && !/^```/.test(lines[i])) code.push(lines[i]);
      const pre = document.createElement("pre");
      pre.textContent = code.join("\n");
      root.append(pre);
      continue;
    }
    let m;
    if ((m = line.match(/^(#{1,6})\s+(.*)/))) {
      flush(); list = null;
      const h = document.createElement("h4");
      h.append(...inline(m[2], re));
      root.append(h);
    } else if ((m = line.match(/^\s*(?:[-*+]|(\d+)[.)])\s+(.*)/))) {
      flush();
      const tag = m[1] ? "ol" : "ul";
      if (!list || list.tagName.toLowerCase() !== tag) { list = document.createElement(tag); root.append(list); }
      const li = document.createElement("li");
      li.append(...inline(m[2], re));
      list.append(li);
    } else if (!line.trim()) { flush(); list = null; }
    else { list = null; para.push(line.trim()); }
  }
  flush();
  typeset();
  return root;
}

/** Typeset the math spans now in the page, loading KaTeX (script + stylesheet, from vendor/) the first time. */
function typeset() {
  queueMicrotask(async () => {
    if (!pending.size) return;
    try {
      katex ??= await loadKatex();
    } catch { return; }   // KaTeX missing: the TeX stays as text
    for (const span of [...pending]) {
      pending.delete(span);
      try {
        katex.render(span.dataset.tex, span, { displayMode: span.classList.contains("display"), throwOnError: false, output: "html", strict: "ignore" });
      } catch { /* leave the TeX as text */ }
    }
  });
}

let loading = null;
function loadKatex() {
  loading ??= new Promise((resolve, reject) => {
    const css = document.createElement("link");
    css.rel = "stylesheet";
    css.href = "vendor/katex/katex.min.css";
    document.head.append(css);
    const s = document.createElement("script");
    s.src = "vendor/katex/katex.min.js";
    s.onload = () => (window.katex ? resolve(window.katex) : reject(new Error("katex")));
    s.onerror = reject;
    document.head.append(s);
  });
  return loading;
}
