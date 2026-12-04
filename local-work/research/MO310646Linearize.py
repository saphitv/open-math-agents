import os
from pathlib import Path
import subprocess
import tempfile

def git(*args, env=None):
    return subprocess.check_output(['git', *args], text=True, env=env).strip()

branch = 'refs/heads/oma/mo-310646'
path = 'statements/mo-310646.lean'
old = git('rev-parse', branch)
base = git('rev-parse', 'upstream/main')
assert old == 'dc5079c4c9a46ce4418411f25fa73ae10fa063a9'
assert git('ls-remote','origin',branch).split()[0] == old
assert not git('ls-tree',base,'--',path)
blob = git('rev-parse',f'{old}:{path}')
assert blob == git('hash-object',path)
with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / 'index'))
    git('read-tree',base,env=env)
    git('update-index','--add','--cacheinfo',f'100644,{blob},{path}',env=env)
    tree = git('write-tree',env=env)
head = git('commit-tree',tree,'-p',base,'-m','State the eight-sector area criterion for mo-310646')
assert git('diff','--name-status',base,head) == 'A\t' + path
assert git('rev-parse',f'{head}:{path}') == blob
git('update-ref','refs/oma/recovery/mo-310646-before-linearization',old)
git('push',f'--force-with-lease={branch}:{old}','origin',f'{head}:{branch}')
git('update-ref',branch,head,old)
print(head)
