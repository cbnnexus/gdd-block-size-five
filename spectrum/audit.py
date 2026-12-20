"""Check the interface between the published 2^15 reduction and both searches.
This reads replay products. It does not substitute for actually running the proofs.
"""
from pathlib import Path
import re
import sys
from verify import need, pinned, reject

C = range(5)
TRANS = (1,)*5

def menu(n,rows,i):
    # Bounded product of generating functions, one factor per incident shape.
    # Exponents count incidences and partners, including the point itself.
    target = (7,)+tuple(2*x+5*(i==j) for j,x in enumerate(n))
    terms = [((0,)*6,())]
    for s,m in rows:
        new = []
        for degree,vec in terms:
            for k in range(1+min(7,m) if s[i] else 1):
                t = tuple(x+k*y for x,y in zip(degree,(1,)+s))
                if any(x>y for x,y in zip(t,target)):
                    break
                new.append((t,vec+(k,)))
        terms = new
    return {v for d,v in terms if d==target}

def parse(text):
    lines = iter(text.splitlines())
    def row(length):
        s = next(lines,"")
        need(re.fullmatch("[0-9]+( [0-9]+)*",s),"malformed line")
        v = tuple(map(int,s.split()))
        need(len(v)==length, "width")
        return v
    cases = []
    for idx in range(29):
        num,*n,width = row(7)
        need(num==idx and 1<=width<=22,"header")
        need(n==([[7,2,2,2,2],[5,4,3,2,1]][idx] if idx<2 else [3]*5),"class sizes")
        rows = []
        for _ in range(width):
            v = row(6)
            s,m = v[:5],v[5]
            need(sum(s)==5 and m>0 and all(s[i]<=n[i] for i in C),"shape")
            if idx>=2 and s!=TRANS:
                need(s.count(0)==2 and m<=6,"balanced search bounds")
            rows.append((s,m))
        need(len(dict(rows))==width and TRANS in dict(rows) and sum(dict(rows).values())==42,
             "shape multiplicities")
        for a in C:
            for b in C:
                need(sum(m*s[a]*(s[b]-(a==b)) for s,m in rows)==4*n[a]*(n[b]-(a==b)),
                     "color pairs")
        locals_ = []
        for _ in C:
            size, = row(1)
            opts = {row(width) for _ in range(size)}
            need(len(opts)==size,"duplicate vector")
            locals_.append(opts)
        cases.append((n,rows,locals_))
    need(next(lines,None) is None,"trailing input")
    return cases

def prerequisites(cases):
    count = 0
    for idx,(n,rows,opts) in enumerate(cases):
        for i in C:
            need(menu(n,rows,i)==opts[i],f"local menu {idx}/{i}")
            count += len(opts[i])
        if idx==0:
            order = [1,3,4,2]
            for i,j in zip(order,order[1:]+order[:1]):
                v, = opts[j]
                d = {s:v[k] for k,(s,m) in enumerate(rows)}
                need(d[TRANS]==2 and sum(d[s] for s in d if s[i]==2 and s[j]==1)==1,
                     "case 0 transversal and singleton roles")
        if idx==1:
            need(opts[4]=={(0,1,0,4,0,0,0,0,2)}, "case 1 E projection")
        if idx==24:
            need(all(m==3 for s,m in rows if s!=TRANS) and len(rows)==9, "case 24")
            need(all(s[0]==0 or s[0]==2 and sorted(s)==[0,0,1,2,2]
                     for s,m in rows if s!=TRANS), "case 24 roles")
        if idx==28:
            need(dict(rows)[TRANS]==12,"case 28 transversals")
            for i in C:
                v, = opts[i]
                for k,(s,m) in enumerate(rows):
                    need(v[k]==(2 if s==TRANS else s[i]),"case 28 local degrees")
    need(count==2439,"menu size")

def logs(lean,first,second):
    need("profiles.txt matches Lean (86944 characters" in lean and
         "'Profiles.searchReduction' depends on axioms: [propext, Classical.choice, Quot.sound, Lean.ofReduceBool]" in lean,
         "Lean reduction")
    for log in (lean,first,second):
        need(not re.search(r"FOUND|sorryAx|Traceback|\blimit\b|SKIP|error:",log),"failed replay")
    need("All 29 profiles exhausted." in first and "ZERO SOLUTIONS" in second and
         "[STAGE 4 PASS]" in second and "OVERALL INDEPENDENT CHECK: PASS" in second,
         "incomplete replay")
    need("zero exhausted 3856 212608 " in first and "projections=3856 opts=212608 " in second,
         "case 0")
    need("one exhausted 578 107328 4305314 27392 28416 27392 0 " in first and
         "projections=4624 (8*578) B_sols=219136 (8*27392) A_sols=0 " in second,"case 1")
    need("survivors=559872 full_c0_alignments=725594112]" in second,"case 24")
    need("cycle exhausted 6867360 3250220 16 " in first and
         "partial=6867360 full_dd=3250220 cycle_hits=16 " in second,"case 28")
    a = re.findall(r"^search exhausted (\d+) (\d+) \d+ (\d+) ",first,re.M)
    b = re.findall(r"^\[PROFILE (\d+) EXHAUSTED\].* cliques=(\d+) nodes=\d+ finals=(\d+) ",second,re.M)
    need(a==b and [int(v[0]) for v in a]==list(range(2,28)), "balanced counters")
    need(list(map(int,re.findall(r"^\[PROFILE (\d+) EXHAUSTED\]",second,re.M)))==list(range(29)),
         "exhaustion markers")

def read(path):
    data = Path(path).read_bytes()
    return data.decode("utf-16" if data.startswith(b"\xff\xfe") else "utf-8-sig").replace("\r\n","\n")

def main(folder,lean,first,second):
    f = Path(folder)
    text = read(f/"profiles.txt")
    pinned(text.encode("ascii"),"337e3f2aff8ebb38a478d20e76b52194a39ada38d262c88d1574ef8fcb2f8329")
    cases = parse(text)
    need(cases==parse(read(f/"independent_profiles.txt")),"search inputs disagree")
    prerequisites(cases)
    a,b,c = map(read,(lean,first,second))
    logs(a,b,c)
    reject(parse,text.replace("0 7 2 2 2 2 8","0 7 2 2 2 2 7"))
    reject(logs,a,b,c.replace("[PROFILE 24 EXHAUSTED]",""))
    reject(logs,a,b,c.replace("cliques=192 ","cliques=193 "))
    print("PASS  29 tables, 2439 local vectors, both sets of search counters and controls")

if __name__=="__main__":
    main(*sys.argv[1:])
