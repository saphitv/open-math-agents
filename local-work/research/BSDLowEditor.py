from pathlib import Path
import sys, subprocess, json, threading, queue, time, os
d=Path('../work').resolve()
f=d/'BSDLowChecked.lean'; log=d/'BSDLowEditor.log'; done=d/'BSDLowEditorDone'; stop=d/'BSDLowEditorStop'
for path in (done,stop):path.unlink(missing_ok=True)
uri=f.as_uri()
p=subprocess.Popen(['lean','--server'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=open(d/'BSDLowEditor.stderr','wb'))
q=queue.Queue()
def listen():
 try:
  while True:
   line=p.stdout.readline()
   if not line:break
   n=int(line.decode().strip().split(':')[1])
   while p.stdout.readline().strip():pass
   q.put(json.loads(p.stdout.read(n)))
 finally:q.put(None)
threading.Thread(target=listen,daemon=True).start()
def send(obj):
 data=json.dumps({'jsonrpc':'2.0',**obj}).encode()
 p.stdin.write(f'Content-Length: {len(data)}\r\n\r\n'.encode()+data);p.stdin.flush()
version=0;text='';opened=False
try:
 send({'id':1,'method':'initialize','params':{'processId':os.getpid(),'rootUri':Path.cwd().as_uri(),'capabilities':{'textDocument':{'publishDiagnostics':{'versionSupport':True}}},'initializationOptions':{'hasWidgets':False}}})
 limit=time.monotonic()+1200
 while time.monotonic()<limit and not stop.exists():
  try:msg=q.get(timeout=.4)
  except queue.Empty:msg={}
  if msg is None:break
  if msg.get('id')==1 and 'result' in msg:
   send({'method':'initialized','params':{}});opened=True
  if opened:
   new=f.read_text()
   if new!=text:
    text=new;version+=1;done.unlink(missing_ok=True)
    v={'uri':uri,'version':version}
    if version==1:send({'method':'textDocument/didOpen','params':{'textDocument':{**v,'text':text,'languageId':'lean4'}}})
    else:send({'method':'textDocument/didChange','params':{'textDocument':v,'contentChanges':[{'text':text}]}})
    send({'id':100+version,'method':'textDocument/waitForDiagnostics','params':{'uri':uri,'version':version}})
  if msg.get('method')=='textDocument/publishDiagnostics':
   par=msg['params']
   if par.get('version',version)==version and par.get('uri')==uri:
    lines=['%d:%d [%s] %s'%(v['range']['start']['line']+1,v['range']['start']['character']+1,v.get('severity'),v['message']) for v in par['diagnostics']]
    log.write_text('\n'.join(lines)+'\n')
  if msg.get('id')==100+version and 'result' in msg:done.write_text(str(version))
  if msg.get('id')==100+version and 'error' in msg:print(msg,flush=True)
finally:
 if p.poll() is None:
  try:send({'id':2,'method':'shutdown','params':None});send({'method':'exit','params':None});p.wait(timeout=3)
  except Exception:p.terminate()
