import {solveSchedule} from '/solve.mjs';
import loadHighs from '/highs.mjs';
const ready = Promise.all([
  WebAssembly.instantiateStreaming(fetch('/core.wasm'),{}).then(r=>r.instance.exports),
  loadHighs({locateFile:()=>new URL('/highs.wasm',self.location.href).href}),
]);
function call(core,input) {
  const bytes = new TextEncoder().encode(JSON.stringify(input));
  const ptr = core.qa_alloc(bytes.length);
  new Uint8Array(core.memory.buffer,ptr,bytes.length).set(bytes);
  let packed;
  try { packed = core.qa_request(ptr,bytes.length); }
  finally { core.qa_free(ptr,bytes.length); }
  const out = Number(packed & 0xffffffffn), len = Number(packed >> 32n);
  let result;
  try { result = JSON.parse(new TextDecoder().decode(new Uint8Array(core.memory.buffer,out,len))); }
  finally { core.qa_free(out,len); }
  if (result.error) throw Error(result.error);
  return result.ok;
}
self.onmessage = async ({data}) => {
  const {id,input} = data;
  try {
    const [core,highs] = await ready;
    if (input.op === 'catalog') { self.postMessage({id,result:call(core,input)}); return; }
    const result=solveSchedule(input, request=>call(core,request), highs, progress=>self.postMessage({id,progress}));
    self.postMessage({id,result});
  } catch (error) { self.postMessage({id,error:String(error.message ?? error)}); }
};
