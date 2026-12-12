"""Check all rendered card destinations and links against the actual source text."""
import json, re
from functools import lru_cache
from make_tasks import ROOT, read, check, parse
from guide_details import ORIGINAL, API

@lru_cache(None)
def source(name):
    return read(ROOT/name).splitlines()

def main():
    db,order=parse()
    data=json.loads(read(ROOT/'tasks.json'))
    tasks=data['tasks']
    check(set(db)==set(tasks) and data['order']==order,'Task registry mismatch')
    article=source('../论文全文/'+ORIGINAL)
    reverse=read(ROOT/'08-原文与任务对照.md').split('<a id="bytask"></a>')[-1].splitlines()
    sigs=json.loads(read(ROOT/'guide_signatures.json'))
    api=read(ROOT/API)
    checked=set()
    spans=lookups=uses=defs=0
    for k,i in tasks.items():
        card=read(ROOT/'任务卡'/(k+'.md'))
        check(all(card.count('## '+s+'\n')==1 for s in ['原文对照','数学目标','Lean 形式化说明','交付与独立验收']),k+' missing section')
        check(card.count('```')%2==0 and card.count('$')%2==0,k+' Markdown imbalance')
        for key in ['sourceStep','leanStrategy','safeguard','result','signature']:
            check(i[key] and i[key] in card,k+' missing '+key)
        for key in ['inputs','users','result','type','line','module']:
            check(i[key]==db[k][key],k+' inconsistent '+key)
        rows=[row for row in reverse if row.startswith('|['+k+']')]
        check(len(rows)==1,k+' missing reverse lookup')
        check(i['sourceSpans'],k+' missing source')
        for a in i['sourceSpans']:
            spans+=1
            x,y=a['start'],a['end']
            check(1<=x<=y<=len(article) and a['url'].endswith('#L'+str(x)),k+' source bounds')
            check('](../'+a['url']+')' in card and ']('+a['url']+')' in rows[0],k+' source link')
            if a['search']:
                lookups+=1
                check(a['search'] in card and any(a['search'] in line for line in article[x-1:y]),k+' search string')
        for name,url in i['definitions'].items():
            defs+=1
            src,n=url.split('#L')
            check('](../'+url+')' in card and re.search(r'\b'+re.escape(name)+r'(?![\w\'])',source(src)[int(n)-1]),k+' definition '+name)
        for other in i['inputs']+[k]:
            t=db[other]
            f=t['module'].replace('.','/')+'.lean'
            check(f'](../{f}#L{t["line"]})' in card and source(f)[t['line']-1].startswith('def '+other+' : Prop'),k+' input link '+other)
        for d in i['declarations']:
            uses+=1
            name=d['name']
            anchor='<a id="'+d['url'].split('#')[1]+'"></a>'
            check('](../'+d['url']+')' in card and api.count(anchor)==1,k+' declaration link')
            block=api.split(anchor,1)[1].split('<a id=',1)[0]
            check(sigs[name] in block and '](任务卡/'+k+'.md)' in block,k+' signature or backlink '+name)
            checked.add(name)
    check(checked==set(sigs),'Unused or missing Lean signatures')
    print(len(tasks),'cards verified,',spans,'source ranges,',lookups,'search phrases,',defs,'definition links,',uses,'references to',len(checked),'declarations.')
if __name__=='__main__': main()
