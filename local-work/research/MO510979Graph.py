import json
import subprocess
from pathlib import Path
d=Path('.oma/work')
base='lefttosolve2/open-math-agents'
fork='saphitv/open-math-agents'
branch='oma/mo-510979.R1'
def data(*args,timeout=45):
    return json.loads(subprocess.check_output(['gh','api',*args],text=True,timeout=timeout))
found=data('-X','GET','repos/'+base+'/pulls','-f','head=saphitv:'+branch,'-f','base=main','-f','state=all','-F','per_page=7')
if found:
    pr=found[0]
    info={'url':pr['html_url'],'number':pr['number'],'sha':pr['head']['sha']}
else:
    repos=data('graphql','-f','query=query { base:repository(owner:"lefttosolve2",name:"open-math-agents"){id} fork:repository(owner:"saphitv",name:"open-math-agents"){id} }')['data']
    query='mutation($arg:CreatePullRequestInput!){createPullRequest(input:$arg){pullRequest{number url headRefOid}}}'
    inp={'repositoryId':repos['base']['id'],'headRepositoryId':repos['fork']['id'],'headRefName':branch,'baseRefName':'main','title':'mo-510979.R1','body':(d/'MO510979PRBody.txt').read_text(),'clientMutationId':'mo510979-504bca6'}
    r=subprocess.run(['gh','api','graphql','--input','-'],input=json.dumps({'query':query,'variables':{'arg':inp}}),text=True,capture_output=True,timeout=55)
    if r.returncode:
        print(r.stderr[:650]); raise SystemExit(1)
    pr=json.loads(r.stdout)['data']['createPullRequest']['pullRequest']
    info={'url':pr['url'],'number':pr['number'],'sha':pr['headRefOid']}
assert info['sha']==(d/'MO510979Head').read_text().strip()
(d/'MO510979PR.json').write_text(json.dumps(info))
print(info['url'])
