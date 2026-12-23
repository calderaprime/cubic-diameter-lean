#!/usr/bin/env python3
"""sat2lean.py: CNF + LRAT refutation -> Lean modules for SatKernel (lean-upper/SatKernel.lean).

  sat2lean.py --cnf X.cnf --lrat X.lrat --tags X.tags --vars X.vars --ctors D,F,... \
              --base BaseModule --ns Name.Space --prob P --thm no_inputs --out DIR --mod Prefix [--pkg Package.Of.Parts] [--size 250000]

X.cnf   DIMACS. The literals of a clause stand in the order of the family's statement.
X.lrat  proof with the clause numbers of X.cnf (cadical --lrat); it is trimmed with lrat-trim first (ascii, pure RUP).
X.tags  line i = clause i:   family p1 p2 ...        (the natural-number parameters of the family)
X.vars  line i = variable i: constructor a1 a2 ...   (constructors in --ctors, in the order of the inductive type)
BaseModule contains `sat_problem P : Inputs` and one `sat_family P family := ...` per family.
--size: a part ends when hints + 10 * (constants) + 30 * (new variables) reaches it (250000: at most about 1 GB and one minute per part).
Output: DIR/Prefix0.lean, Prefix1.lean, ... (each imports the one before); the last one contains theorem --thm.
Nothing here is trusted: Lean's kernel checks every step.
"""
import sys, argparse, subprocess, os, collections
from array import array
KMAX=8; THR=12
SYM=[chr(c) for c in range(35,127) if c!=92]; assert len(SYM)==91
def num(x):
    s=''
    while x>=60: s+=SYM[60+(x-60)%31]; x=(x-60)//31
    return s+SYM[x]
def readcnf(f):
    out=[]; cur=[]
    for l in open(f):
        if l[0] in 'pc': continue
        for t in l.split():
            if t=='0': out.append(tuple(cur)); cur=[]
            else: cur.append(int(t))
    return out
def readlrat(f,m):
    lem=[]
    for l in open(f):
        t=l.split()
        if t[1]=='d': continue
        z=t.index('0',1); h=array('q',map(int,t[z+1:-1]))
        if any(x<0 for x in h): sys.exit('RAT step: not supported')
        i=int(t[0])
        if i<=m: sys.exit('clause number of a derived clause is too small')
        lem.append((i,tuple(map(int,t[1:z])),h))
        if t[1]=='0': break
    return lem
def replay(cl,c,h):
    """list of (index, clause, pivot or 0, arguments); an argument is ('x', position in c) or ('n', index of a node)"""
    val={-l:('x',i) for i,l in enumerate(c)}; nodes=[]
    for x in h:
        un=None; args=[]
        for l in cl[x]:
            r=val.get(-l)
            if r is None:
                if un is not None and un!=l: sys.exit(f'hint {x} is not a unit clause')
                un=l
            else: args.append(r)
        if un is None: nodes.append((x,0,args)); break
        if un in val: continue
        nodes.append((x,un,args)); val[un]=('n',len(nodes)-1)
    else: sys.exit('no conflict at the end of the hints')
    keep=set(); st=[len(nodes)-1]
    while st:
        i=st.pop()
        if i in keep: continue
        keep.add(i); st+=[r[1] for r in nodes[i][2] if r[0]=='n']
    return [(i,)+nodes[i] for i in sorted(keep)]
class Part:
    def __init__(s): s.b=[]; s.vars={}; s.forms={}; s.nodes=0; s.lem=0; s.fams={}; s.start=0; s.new=0
def main():
    ap=argparse.ArgumentParser()
    for o in 'cnf lrat tags vars ctors base ns prob thm out mod'.split(): ap.add_argument('--'+o,required=True)
    ap.add_argument('--pkg',help='module path of the parts (default: that of --base)')
    ap.add_argument('--size',type=int,default=250000); ap.add_argument('--trimmed',action='store_true',help='the proof is already trimmed ascii')
    ap.add_argument('--lrat-trim',default=os.path.expanduser('~/sat/bc/lrat-src/lrat-trim'))
    A=ap.parse_args()
    inp=readcnf(A.cnf); m=len(inp); raw={i+1:c for i,c in enumerate(inp)}
    f=A.lrat
    if not A.trimmed:
        f=os.path.join(A.out,A.mod+'.trim.lrat')
        r=subprocess.run([A.lrat_trim,'-a','-f',A.cnf,A.lrat,f],capture_output=True,text=True)
        if 's VERIFIED' not in r.stdout: sys.exit('lrat-trim: not verified\n'+r.stdout+r.stderr)
    lem=readlrat(f,m)
    if not lem or lem[-1][1]!=(): sys.exit('the proof does not end with the empty clause')
    used={x for _,_,h in lem for x in h if x<=m}
    cl={i:tuple(dict.fromkeys(raw[i])) for i in used}
    for i,c,_ in lem: cl[i]=tuple(dict.fromkeys(c))
    tags=[l.split() for l in open(A.tags)]; vs=[l.split() for l in open(A.vars)]
    if len(tags)!=m: sys.exit('tags: wrong number of lines')
    ctors=A.ctors.split(',')
    uses=collections.defaultdict(collections.Counter)
    for i,_,h in lem:
        for (_,x,p,_) in replay(cl,cl[i],h): uses[x][p]+=1
    P=Part(); np=0; const={}; nc=0; stat=collections.Counter()
    gv={}       # variables that have their names already
    pre=A.pkg+'.' if A.pkg else A.base.rsplit('.',1)[0]+'.' if '.' in A.base else ''
    def flush(end=''):
        nonlocal P,np
        hd=[num(len(P.vars))]
        for v in P.vars:
            if v in gv: hd+=[num(gv[v]),num(0)]; continue
            gv[v]=len(gv); t=vs[v-1]; hd+=[num(gv[v]),num(1),num(ctors.index(t[0]))]+[num(int(x)) for x in t[1:]]
        s=''.join(hd+P.b); stat['characters']+=len(s); stat['hints']+=P.nodes
        s='\n'.join(s[i:i+4000] for i in range(0,len(s),4000))
        imp=A.base if np==0 else f'{pre}{A.mod}{np-1}'
        with open(os.path.join(A.out,f'{A.mod}{np}.lean'),'w',newline='\n') as o:
            o.write(f'module\n\npublic import {imp}\n\n/-! Generated by sat2lean.py (part {np}): derived clauses of a refutation, checked by the kernel. -/\n\npublic section\n\nnamespace {A.ns}\n\n')
            o.write(f'sat_part {A.prob} [{", ".join(P.fams)}] "{s}"\n{end}\nend {A.ns}\n')
        P=Part(); P.start=nc; np+=1
    def w(*xs): P.b+=map(num,xs)
    def code(l):
        v=abs(l)
        if v not in P.vars: P.vars[v]=len(P.vars); P.new+=v not in gv
        return 2*P.vars[v]+(l<0)
    def lits(c): w(len(c),*[code(l) for l in c])
    def form(x,p):
        nonlocal nc
        f=P.forms.get((x,p))
        if f is not None: return f
        if x<=m and (x,0) not in const and (x,'raw') not in const:
            dup=len(raw[x])!=len(cl[x]); t=tags[x-1]
            const[x,'raw' if dup else 0]=nc; w(2,nc); lits(raw[x]); w(P.fams.setdefault(t[0],len(P.fams)),*map(int,t[1:])); nc+=1; stat['input clauses']+=1
        if x<=m and (x,0) not in const:   # repeated literals: one derived clause without them
            g=form(x,'raw'); const[x,0]=nc; w(1,nc); lits(cl[x]); w(0,1,g,*[cl[x].index(l) for l in raw[x]]); nc+=1
        if p=='raw' or (x,p) in const: c=const[x,p]; j=0
        elif len(cl[x])>KMAX or uses[x][p]>=THR:
            g=form(x,0); c=cl[x]; q=c.index(p); k=len(c)
            const[x,p]=nc; w(1,nc); lits([l for l in c if l!=p]); w(code(p)+1,1,g,*[t if t<q else k-1 if t==q else t-1 for t in range(k)])
            c=nc; nc+=1; j=0; stat['solved forms']+=1
        else: c=const[x,0]; j=cl[x].index(p)+1
        f=len(P.forms); P.forms[x,p]=f; w(0,c,j); return f
    for i,_,h in lem:
        if P.nodes+10*(nc-P.start)+30*P.new>=A.size: flush()
        N=replay(cl,cl[i],h); c=cl[i]; u=list(uses[i]); p=u[0] if len(u)==1 else 0
        fs=[form(x,pp) for (_,x,pp,_) in N]; oth=[l for l in c if l!=p]
        const[i,p]=nc; w(1,nc); nc+=1; lits(oth); w(code(p)+1 if p else 0,len(N))
        pos={c.index(l):q for q,l in enumerate(oth)}
        if p: pos[c.index(p)]=len(oth)
        base=len(oth)+(1 if p else 0); idx={}
        for q,(o,x,pp,a) in enumerate(N):
            idx[o]=base+q; w(fs[q],*[pos[r[1]] if r[0]=='x' else idx[r[1]] for r in a])
        P.nodes+=len(N); P.lem+=1
    flush(f'\nsat_end {A.prob} {A.thm} {const[lem[-1][0],0]}\n')
    print(f'{np} parts, {len(lem)} derived clauses, {stat["hints"]} hints, {stat["input clauses"]} input clauses, {stat["solved forms"]} solved forms, {nc} constants, {stat["characters"]} characters')
if __name__=='__main__': main()
