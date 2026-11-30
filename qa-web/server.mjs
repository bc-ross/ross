import http from 'node:http';
import { readFile } from 'node:fs/promises';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
const root = fileURLToPath(new URL('../', import.meta.url));
const routes = {
  '/core.wasm': 'target/wasm32-unknown-unknown/debug/ross_rebuild_core.wasm',
  '/highs.mjs': 'node_modules/highs/build/highs.mjs',
  '/highs.wasm': 'node_modules/highs/build/highs.wasm',
};
const types = { '.html':'text/html', '.css':'text/css', '.mjs':'text/javascript', '.wasm':'application/wasm' };
http.createServer(async (req,res) => {
  try {
    const url = new URL(req.url,'http://localhost');
    const allowed = ['/', '/app.mjs', '/worker.mjs', '/solve.mjs', '/placement.mjs', '/style.css'];
    const name = routes[url.pathname] ?? (allowed.includes(url.pathname) ? `qa-web/${url.pathname === '/' ? 'index.html' : url.pathname.slice(1)}` : null);
    if (!name) { res.writeHead(404); res.end('Not found'); return; }
    const data = await readFile(path.join(root,name));
    res.writeHead(200,{'Content-Type':types[path.extname(name)] ?? 'application/octet-stream','Cache-Control':'no-store','X-Content-Type-Options':'nosniff'}); res.end(data);
  } catch { res.writeHead(500); res.end('Missing asset. Build the Rust WASM target first.'); }
}).listen(4173,'127.0.0.1',()=>process.stdout.write('ROSS QA: http://127.0.0.1:4173\n'));
