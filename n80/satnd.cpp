// satnd: writes the theorems of a refutation (the texts of `sat_rup` in Part0.lean, Part1.lean, ...) in Lean's export format, one stream per part,
// for a second kernel. Nothing here is trusted: the stream is what the other kernel checks, and `glue` compares the streams with each other.
//   satnd [-from I] [-to J] PREFIX COMMAND PART0.lean PART1.lean ...
// PREFIX   leanexport of the base module's constants (definitions, families, rules), with proofs
// COMMAND  gets the stream of each part on its standard input (run by bash with pipefail; {} = number of the part)
// The stream of part i: PREFIX; the variables used in the part (definitions, rules); the clauses of earlier parts used here, as axioms; the solved
// forms used here; the clauses of the part, as theorems; in the last part the theorem of `sat_end`.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <sys/wait.h>
#include <unordered_map>
#include <vector>
using namespace std;
typedef uint32_t E; typedef uint64_t U;
[[noreturn]] static void die(const string&s){ fprintf(stderr,"satnd: %s\n",s.c_str()); exit(1); }
static string slurp(const string&f){ FILE*h=fopen(f.c_str(),"rb"); if(!h) die("cannot read "+f); string s; char b[65536]; size_t n; while((n=fread(b,1,sizeof b,h))) s.append(b,n); fclose(h); return s; }

// ---- the prefix: a small JSON reader
struct J { char k=0; string s; vector<J> a; vector<pair<string,J>> o; const J&operator[](const char*x)const{ for(auto&p:o) if(p.first==x) return p.second; die(string("prefix: no field ")+x); } bool has(const char*x)const{ for(auto&p:o) if(p.first==x) return true; return false; } U n()const{ return strtoull(s.c_str(),0,10); } };
static J json(const char*&p){ J j; if(*p=='{'){ j.k='o'; p++; while(*p!='}'){ if(*p==',') p++; J key=json(p); if(*p!=':') die("prefix: bad JSON"); p++; j.o.emplace_back(key.s,json(p)); } p++; }
  else if(*p=='['){ j.k='a'; p++; while(*p!=']'){ if(*p==',') p++; else j.a.push_back(json(p)); } p++; }
  else if(*p=='"'){ j.k='s'; p++; while(*p!='"'){ if(*p=='\\'){ j.s+=*p++; } if(!*p) die("prefix: bad JSON"); j.s+=*p++; } p++; }
  else { j.k='n'; while(*p&&!strchr(",}]:",*p)) j.s+=*p++; } return j; }

// ---- hash consing of what has been written; keys: kind, two numbers
struct Tab { vector<U> k1,k2; vector<E> v; size_t n=0; void init(size_t c){ k1.assign(c,0); k2.assign(c,0); v.assign(c,0); n=0; }
  static size_t h(U a,U b){ U x=a*0x9E3779B97F4A7C15ULL^(b+0x7F4A7C15)*0xC2B2AE3D27D4EB4FULL; x^=x>>29; x*=0xBF58476D1CE4E5B9ULL; return x^(x>>32); }
  E*at(U a,U b){ size_t m=v.size()-1,i=h(a,b)&m; while(v[i]&&(k1[i]!=a||k2[i]!=b)) i=(i+1)&m; k1[i]=a; k2[i]=b; return &v[i]; }
  void add(E*e,E x){ *e=x+1; if(++n*2>v.size()){ Tab t; t.init(2*v.size()); for(size_t i=0;i<v.size();i++) if(v[i]) *t.at(k1[i],k2[i])=v[i]; t.n=n; swap(*this,t); } } };
static Tab X0,X;                                                 // expressions: of the prefix, now
static map<pair<E,string>,E> N0,NS; static unordered_map<U,E> NN0,NN; static E nn0,ne0,nn,ne;      // names, numbers of names and expressions
static FILE*out; static string buf; static bool on;
static void w(const char*s){ if(on) buf+=s; } static void w(U x){ if(!on) return; char t[24]; int i=24; do t[--i]='0'+x%10; while(x/=10); buf.append(t+i,24-i); }
static void fl(bool all=false){ if(on&&(all||buf.size()>(1<<20))){ if(fwrite(buf.data(),1,buf.size(),out)!=buf.size()) die("cannot write"); buf.clear(); } }
enum { APP=1, LAM, PI, BV, CST, NAT, SRT };
static inline U key(U k,U a){ return k<<60|a; }
static E app(E f,E a){ E*e=X.at(key(APP,f),a); if(*e) return *e-1; E i=ne++; X.add(e,i); w("{\"app\":{\"arg\":"); w(a); w(",\"fn\":"); w(f); w("},\"ie\":"); w(i); w("}\n"); return i; }
static E xname,nameP;
static E bind(int k,E t,E b){ E*e=X.at(key(k,t),U(b)<<32|xname); if(*e) return *e-1; E i=ne++; X.add(e,i);
  if(k==LAM){ w("{\"ie\":"); w(i); w(",\"lam\":{\"binderInfo\":\"default\",\"body\":"); w(b); w(",\"name\":"); w(xname); w(",\"type\":"); w(t); w("}}\n"); }
  else { w("{\"forallE\":{\"binderInfo\":\"default\",\"body\":"); w(b); w(",\"name\":"); w(xname); w(",\"type\":"); w(t); w("},\"ie\":"); w(i); w("}\n"); } return i; }
static E lam(E t,E b){ return bind(LAM,t,b); } static E pi(E t,E b){ return bind(PI,t,b); }
static E bv(U n){ E*e=X.at(key(BV,n),0); if(*e) return *e-1; E i=ne++; X.add(e,i); w("{\"bvar\":"); w(n); w(",\"ie\":"); w(i); w("}\n"); return i; }
static E nat(U n){ E*e=X.at(key(NAT,n),0); if(*e) return *e-1; E i=ne++; X.add(e,i); w("{\"ie\":"); w(i); w(",\"natVal\":\""); w(n); w("\"}\n"); return i; }
static E cst(E n){ E*e=X.at(key(CST,n),0); if(*e) return *e-1; E i=ne++; X.add(e,i); w("{\"const\":{\"name\":"); w(n); w(",\"us\":[]},\"ie\":"); w(i); w("}\n"); return i; }
static E str(E p,const string&s){ auto r=NS.emplace(make_pair(p,s),nn); if(r.second){ nn++; w("{\"in\":"); w(r.first->second); w(",\"str\":{\"pre\":"); w(p); w(",\"str\":\""); w(s.c_str()); w("\"}}\n"); } return r.first->second; }
static E num(E p,U n){ if(n>>32) die("number too large"); auto r=NN.emplace(U(p)<<32|n,nn); if(r.second){ nn++; w("{\"in\":"); w(r.first->second); w(",\"num\":{\"i\":"); w(n); w(",\"pre\":"); w(p); w("}}\n"); } return r.first->second; }
static E dotted(const string&s){ E p=0; size_t i=0; for(;;){ size_t j=s.find('.',i); p=str(p,s.substr(i,j==string::npos?j:j-i)); if(j==string::npos) return p; i=j+1; } }
static U nthm=0,nax=0,nhint=0;
static void thm(E n,E t,E v){ nthm++; w("{\"thm\":{\"all\":["); w(n); w("],\"levelParams\":[],\"name\":"); w(n); w(",\"type\":"); w(t); w(",\"value\":"); w(v); w("}}\n"); fl(); }
static void axm(E n,E t){ nax++; w("{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":"); w(n); w(",\"type\":"); w(t); w("}}\n"); fl(); }
static E prop;
static void def(E n,E v){ w("{\"def\":{\"all\":["); w(n); w("],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":"); w(n); w(",\"safety\":\"safe\",\"type\":"); w(prop); w(",\"value\":"); w(v); w("}}\n"); fl(); }

// ---- the text
static const unsigned char*T; static size_t Tn,Ti; static vector<unsigned char> text;
static U rd(){ U x=0,f=1; for(;;){ if(Ti>=Tn) die("the text is damaged"); U d=T[Ti++]; x+=f*d; if(d<60) return x; f*=31; if(f>(U(1)<<57)) die("number too large"); } }
static vector<int> rdbits(){ size_t a=Ti; while(Ti<Tn&&T[Ti]>=60) Ti++; if(Ti>=Tn) die("the text is damaged"); Ti++; vector<uint32_t> b; for(size_t i=Ti;i-->a;){ U c=T[i]; for(auto&y:b){ U v=U(y)*31+c; y=v; c=v>>32; } if(c) b.push_back(c); }
  vector<int> r; for(size_t i=0;i<b.size();i++) for(int j=0;j<32;j++) if(b[i]>>j&1) r.push_back(32*i+j); return r; }
struct Var { int c=-1; vector<U> a; }; static vector<Var> vars;
struct Cl { vector<E> l; bool dir=false; }; static vector<Cl> cls;   // literals 2 i + s (s = 1: negative), the solved literal last
static vector<E> ty,rule_,fact; static vector<U> stamp; static U cur=0;
static E F,P_,P_c,P_s,P_d; static map<pair<int,int>,E> dirs;
static E dirc(int k,int j){ auto r=dirs.emplace(make_pair(k,j),0); if(r.second) r.first->second=cst(num(num(P_d,k),j)); return r.first->second; }
static E cname(U c){ return num(P_c,c); }
static E ctyp(const Cl&c){ size_t k=c.l.size(); E r=c.dir?ty[c.l[k-1]^1]:F; if(c.dir) k--; while(k--) r=pi(ty[c.l[k]],r); return r; }
static E solvedForm(E c,const vector<E>&l,size_t j){ E h=dirc(l.size(),j); for(size_t i=0;i<l.size();i++) if(i!=j) h=app(h,ty[l[i]]); return app(app(app(app(h,ty[l[j]]),ty[l[j]^1]),rule_[l[j]]),c); }

int main(int ac,char**av){
  int from=0,to=1<<30,ai=1; while(ai+1<ac&&av[ai][0]=='-'){ if(!strcmp(av[ai],"-from")) from=atoi(av[ai+1]); else if(!strcmp(av[ai],"-to")) to=atoi(av[ai+1]); else die("unknown option"); ai+=2; }
  if(ac-ai<3) die("usage: satnd [-from I] [-to J] PREFIX COMMAND PART..");
  string pre=slurp(av[ai]), cmd=av[ai+1]; ai+=2;
  // the prefix
  X.init(1<<16); struct Ex { char k; E a,b; }; vector<Ex> ex; E x0=0; { E zero=0; (void)zero; }
  vector<pair<E,string>> nmv(1); E lvl1=~0u; vector<pair<string,E>> cons;
  for(size_t i=0;i<pre.size();){ size_t j=pre.find('\n',i); if(j==string::npos) die("prefix: cut"); string ln=pre.substr(i,j-i); i=j+1; const char*p=ln.c_str(); J o=json(p);
    if(o.has("in")){ E n=o["in"].n(); if(n!=nmv.size()) die("prefix: names out of order"); if(o.has("str")){ auto&s=o["str"]; NS[{(E)s["pre"].n(),s["str"].s}]=n; nmv.push_back({(E)s["pre"].n(),s["str"].s}); } else { auto&s=o["num"]; NN[s["pre"].n()<<32|s["i"].n()]=n; nmv.push_back({(E)s["pre"].n(),s["i"].s}); } }
    else if(o.has("il")){ if(o.has("succ")&&o["succ"].n()==0) lvl1=o["il"].n(); }
    else if(o.has("ie")){ E e=o["ie"].n(); if(e!=ex.size()) die("prefix: expressions out of order"); Ex y{0,0,0}; U a=0,b=0; int k=0;
      if(o.has("app")){ k=APP; a=o["app"]["fn"].n(); b=o["app"]["arg"].n(); y={'a',(E)a,(E)b}; }
      else if(o.has("bvar")){ k=BV; a=o["bvar"].n(); }
      else if(o.has("natVal")){ if(o["natVal"].s.size()<10){ k=NAT; a=o["natVal"].n(); } }
      else if(o.has("sort")){ k=SRT; a=o["sort"].n(); }
      else if(o.has("const")){ E n=o["const"]["name"].n(); y={'c',n,0}; if(o["const"]["us"].a.empty()){ k=CST; a=n; } else if(o["const"]["us"].a.size()==1){ k=CST; a=n; b=o["const"]["us"].a[0].n()+1; } }
      else if(o.has("lam")||o.has("forallE")){ bool l=o.has("lam"); auto&s=l?o["lam"]:o["forallE"]; y={l?'l':'p',(E)s["type"].n(),(E)s["body"].n()}; if(s["binderInfo"].s=="default"){ k=l?LAM:PI; a=s["type"].n(); b=s["body"].n()<<32|s["name"].n(); } }
      if(k){ E*q=X.at(key(k,a),b); if(*q) die("prefix: double expression"); X.add(q,e); } ex.push_back(y); }
    else if(o.k=='o') for(auto t:{"thm","def","axiom"}) if(o.has(t)) cons.push_back({to_string(o[t]["name"].n()),(E)o[t]["type"].n()}); }
  nn=nmv.size(); ne=ex.size(); (void)x0;
  auto fullname=[&](E n){ string s; while(n){ s=nmv[n].second+(s.empty()?"":".")+s; n=nmv[n].first; } return s; };
  map<string,E> typeOf; for(auto&c:cons) typeOf[fullname(strtoul(c.first.c_str(),0,10))]=c.second;
  // the parts
  struct Part { string prob; vector<string> fams; string end; }; int np=ac-ai; U nextc=0; bool okAll=true;
  // things of the prefix that every stream uses are looked up with output off; whatever is missing is written per stream
  Tab Xp=X; auto NSp=NS; auto NNp=NN; E nnp=nn,nep=ne;
  for(int pi_=0;pi_<np&&pi_<=to;pi_++){                         // nothing after the last part asked for
    string s=slurp(av[ai+pi_]); bool rup=s.find("\nsat_rup ")!=string::npos; size_t i=s.find(rup?"\nsat_rup ":"\nsat_part "); if(i==string::npos) die(string(av[ai+pi_])+": neither sat_rup nor sat_part"); if(!rup) i++; size_t j=s.find(" \"",i), k=s.find("\"\n",j+2); if(j==string::npos||k==string::npos) die("no text");
    string head=s.substr(i+9,j-i-9); for(char&c:head) if(strchr("[],",c)) c=' '; vector<string> hw; { size_t a=0; while(a<head.size()){ while(a<head.size()&&head[a]==' ') a++; size_t b=a; while(b<head.size()&&head[b]!=' ') b++; if(b>a) hw.push_back(head.substr(a,b-a)); a=b; } }
    size_t q=s.find("\nnamespace "); string ns=s.substr(q+11,s.find('\n',q+1)-q-11); text.clear(); for(size_t a=j+2;a<k;a++) if(s[a]!='\n'){ int c=(unsigned char)s[a]; if(c<35||c>126||c==92) die("bad character"); text.push_back(c<92?c-35:c-36); }
    T=text.data(); Tn=text.size(); Ti=0; string endt=s.substr(k+2);
    X=Xp; NS=NSp; NN=NNp; nn=nnp; ne=nep; dirs.clear(); on=pi_>=from&&pi_<=to; nthm=nax=nhint=0;
    if(on){ string c=cmd; size_t z; while((z=c.find("{}"))!=string::npos) c.replace(z,2,to_string(pi_)); string full="exec bash -o pipefail -c '"+c+"'"; out=popen(full.c_str(),"w"); if(!out) die("cannot run the command"); buf=pre; fl(true); }
    // names and constants
    xname=str(0,"x"); { E*z=X.at(key(SRT,0),0); if(!*z) die("prefix: no Prop"); prop=*z-1; }
    auto con=[&](const string&n){ if(!typeOf.count(n)&&n.find("Var.")==string::npos&&n.find("VarX.")==string::npos&&n.find("VarY.")==string::npos) die("prefix: no constant "+n); return cst(dotted(n)); };
    string pr=ns+"."+hw[0]; P_=dotted(pr); P_c=str(P_,"c"); P_s=str(P_,"s"); P_d=str(P_,"d"); E Pa=str(P_,"a"),Pb=str(P_,"b"),Pn=str(P_,"n"),Pp=str(P_,"p"); F=con(pr+".F");
    string S="LeapsInBounds.Proofs.SatKernel."; if(!typeOf.count(S+"mkA")) S="SatKernel.";
    E tInp=typeOf[pr+".inp"]; // Eq T Inp Inp
    if(ex[tInp].k!='a'||ex[ex[tInp].a].k!='a') die("prefix: bad problem"); E inp=ex[tInp].b, T0=ex[ex[ex[tInp].a].a].b; if(ex[T0].k!='p'||ex[ex[T0].a].k!='p') die("prefix: bad problem"); E iota=ex[ex[T0].a].a;
    if(ex[iota].k!='c') die("prefix: bad problem"); string iname=fullname(ex[iota].a);
    auto gen=[&](const char*n){ return app(app(con(S+n),iota),inp); }; E gA=gen("a"),gB=gen("b"),gMA=gen("mkA"),gMB=gen("mkB");
    static const char*CT0[]={"le","red","pt","cnt","eq"}; static const int CN0[]={3,1,2,5,2}; static const char*CTX[]={"le","red","pt","cnt","ek","xc"}; static const int CNX[]={3,1,2,5,2,6}; static const char*CTY[]={"le","red","pt","cnt","ek","xc","pb"}; static const int CNY[]={3,1,2,5,2,6,2}; bool vx=iname.size()>5&&iname.compare(iname.size()-5,5,".VarX")==0, vy=iname.size()>5&&iname.compare(iname.size()-5,5,".VarY")==0; const char*const*CT=vy?CTY:vx?CTX:CT0; const int*CN=vy?CNY:vx?CNX:CN0; const int NC=vy?7:vx?6:5;   // the constructors of the extended models
    E eqr; { E n=dotted("Eq.refl"); E*z=X.at(key(CST,n),U(lvl1)+1); if(!*z){ E i=ne++; X.add(z,i); w("{\"const\":{\"name\":"); w(n); w(",\"us\":["); w(lvl1); w("]},\"ie\":"); w(i); w("}\n"); eqr=i; } else eqr=*z-1; }
    E rfl=app(app(eqr,cst(dotted("Bool"))),cst(dotted("Bool.true")));
    struct Fam { E c; int np,nc; }; vector<Fam> fams; for(size_t a=1;a<hw.size();a++){ string n=pr+".fam."+hw[a]; Fam f{con(n),0,0}; E t=typeOf[n]; while(ex[t].k=='p'){ E d=ex[t].a; if(ex[d].k=='c'&&fullname(ex[d].a)=="Nat"&&!f.nc) f.np++; else { E h=d; int ar=0; while(ex[h].k=='a'){ h=ex[h].a; ar++; } if(ar==3&&ex[h].k=='c'&&fullname(ex[h].a)=="Eq") f.nc++; else break; } t=ex[t].b; } fams.push_back(f); }
    // variables
    static vector<int> decl; auto declare=[&](U g){ if(decl.size()<vars.size()) decl.resize(vars.size(),-1); if(decl[g]==pi_) return; decl[g]=pi_;
      E x=cst(dotted(iname+"."+CT[vars[g].c])); for(U b:vars[g].a) x=app(x,nat(b)); E na=num(Pa,g),nb=num(Pb,g),nn_=num(Pn,g),np_=num(Pp,g);
      def(na,app(gA,x)); def(nb,app(gB,x)); E a_=cst(na),b_=cst(nb); thm(nn_,pi(pi(a_,F),b_),app(gMB,x)); thm(np_,pi(pi(b_,F),a_),app(gMA,x));
      ty[2*g]=a_; ty[2*g+1]=b_; rule_[2*g]=cst(nn_); rule_[2*g+1]=cst(np_); };
    vector<E> loc; U nv=rd(); for(U a=0;a<nv;a++){ U g=rd(); if(g>50000000) die("bad variable"); if(vars.size()<=g) vars.resize(g+1); if(rd()==1){ if(vars[g].c>=0) die("variable defined twice"); int c=rd(); if(c<0||c>=NC) die("bad constructor"); vars[g].c=c; vars[g].a.clear(); for(int b=0;b<CN[c];b++) vars[g].a.push_back(rd()); } if(vars[g].c<0) die("unknown variable");
      loc.push_back(2*g); loc.push_back(2*g+1); if(ty.size()<2*g+2){ ty.resize(2*g+2); rule_.resize(2*g+2); fact.resize(2*g+2); stamp.resize(2*g+2,0); }
      declare(g); }
    auto lit=[&](U x)->E{ if(x>=loc.size()) die("bad literal"); return loc[x]; };
    U c; size_t firstc=cls.size();
    if(!rup){ // `sat_part`: 0 c j (table of forms), 1 c literals pivot n nodes, 2 c literals family parameters
      struct Fo { E h; int k; }; vector<Fo> fo; vector<char> ax(firstc,0);
      while(Ti<Tn){ U k=rd(); U cc=rd(); if(k==0){ U j=rd(); if(cc>=cls.size()) die("unknown clause"); auto&cl=cls[cc]; int n=cl.l.size()-cl.dir; if(!on){ fo.push_back({0,j?n-1:n}); continue; }
          if(cc<firstc&&!ax[cc]){ ax[cc]=1; for(E l:cl.l) declare(l/2); axm(cname(cc),ctyp(cl)); }
          if(!j) fo.push_back({cst(cname(cc)),n}); else { if(cl.dir||(int)j>n) die("bad form"); fo.push_back({solvedForm(cst(cname(cc)),cl.l,j-1),n-1}); } continue; }
        U n=rd(); if(n>Tn) die("the text is damaged"); Cl cl; for(U a=0;a<n;a++) cl.l.push_back(lit(rd()));
        if(k==1){ U p=rd(), m=rd(); if(p){ cl.l.push_back(lit(p-1)); cl.dir=true; } size_t d=cl.l.size(); vector<E> fs; if(on) for(size_t a=0;a<d;a++) fs.push_back(bv(d-1-a)); nhint+=m;
          for(U a=0;a<m;a++){ U f=rd(); if(f>=fo.size()) die("bad form"); E e=fo[f].h; for(int q=0;q<fo[f].k;q++){ U r=rd(); if(on){ if(r>=fs.size()) die("bad argument"); e=app(e,fs[r]); } } if(on) fs.push_back(e); }
          if(on){ if(fs.size()<=d) die("no proof"); E e=fs.back(), r=F; size_t q=d; if(cl.dir){ E x=cl.l[d-1]; r=ty[x^1]; e=app(rule_[x],lam(ty[x],e)); q--; } while(q--){ r=pi(ty[cl.l[q]],r); e=lam(ty[cl.l[q]],e); } thm(cname(cc),r,e); } }
        else { U f=rd(); if(f>=fams.size()) die("bad family"); E e=fams[f].c; for(int a=0;a<fams[f].np;a++){ U x=rd(); if(on) e=app(e,nat(x)); } if(on){ for(int a=0;a<fams[f].nc;a++) e=app(e,rfl); E r=F; for(size_t q=n;q--;) r=pi(ty[cl.l[q]],r); thm(cname(cc),r,e); } }
        if(cc!=cls.size()) die("numbering"); cls.push_back(cl); }
      c=cls.size(); }
    else {
    // the clauses used
    U c0=rd(); if(c0!=nextc) die("the parts do not fit together"); U nt=rd(); vector<U> own; unordered_map<U,vector<int>> mask; unordered_map<U,vector<E>> hd; vector<U> old;
    auto forms=[&](U c,const vector<int>&bits){ auto&cl=cls[c]; auto&h=hd[c]; size_t n=cl.l.size(); h.assign(n,~0u); if(cl.dir) h[n-1]=cst(cname(c)); for(int b:bits) if((size_t)b<n&&h[b]==~0u){
        E l=cl.l[b], e=cst(cname(c)); for(size_t a=0;a<n;a++) e=app(e,bv((int)a<b?n-1-a:(int)a==b?0:n-a)); E t=ty[l^1], v=app(rule_[l],lam(ty[l],e)); for(size_t a=n;a-->0;) if((int)a!=b){ t=pi(ty[cl.l[a]],t); v=lam(ty[cl.l[a]],v); } E nm=num(num(P_s,c),b); thm(nm,t,v); h[b]=cst(nm); } };
    for(U a=0;a<nt;a++){ U r=rd(); auto bits=rdbits(); U c=r%2?c0-1-r/2:c0+r/2; own.push_back(c); mask[c]=bits; if(r%2){ if(c>=c0) die("bad clause"); if(cls[c].l.empty()&&!cls[c].dir) die("clause with no literals"); old.push_back(c); } }
    for(U c:old){ if(on){ for(E l:cls[c].l) declare(l/2); axm(cname(c),ctyp(cls[c])); forms(c,mask[c]); } }
    // the steps
    c=c0; while(Ti<Tn){ U k=rd(), n=rd(); if(n>Tn) die("the text is damaged"); Cl cl; for(U a=0;a<n;a++) cl.l.push_back(lit(rd()));
      if(k&1){ U p=rd(); if(p){ cl.l.push_back(lit(p-1)); cl.dir=true; } size_t d=cl.l.size();
        nhint+=k/2; if(!on){ for(U a=0;a<k/2;a++) rd(); }
        else { cur++; for(size_t a=0;a<d;a++){ fact[cl.l[a]]=bv(d-1-a); stamp[cl.l[a]]=cur; } E e=~0u;
          for(U a=0;a<k/2;a++){ U t=rd(); if(t>=own.size()) die("bad clause"); U x=own[t]; if(x>=c) die("clause used before it is made"); auto&xl=cls[x].l; size_t un=0; while(un<xl.size()&&stamp[xl[un]]==cur) un++;
            auto&h=hd[x]; if(h.size()!=xl.size()) die("clause not in the table"); E hh; if(un==xl.size()) hh=cst(cname(x)); else { hh=h[un]; if(hh==~0u) hh=h[un]=solvedForm(cst(cname(x)),xl,un); }
            for(size_t b=0;b<xl.size();b++) if(b!=un){ if(stamp[xl[b]]!=cur) die("a hint is not a unit clause"); hh=app(hh,fact[xl[b]]); }
            if(un<xl.size()){ E l=xl[un]^1; fact[l]=hh; stamp[l]=cur; e=~0u; } else e=hh; }
          if(e==~0u) die("no conflict"); E r=F; size_t m=d; if(cl.dir){ E x=cl.l[d-1]; r=ty[x^1]; e=app(rule_[x],lam(ty[x],e)); m--; } while(m--){ r=pi(ty[cl.l[m]],r); e=lam(ty[cl.l[m]],e); } thm(cname(c),r,e); } }
      else { if(k/2>=fams.size()) die("bad family"); Fam&f=fams[k/2]; E e=f.c; for(int a=0;a<f.np;a++){ U x=rd(); if(on) e=app(e,nat(x)); } if(on){ for(int a=0;a<f.nc;a++) e=app(e,rfl); E r=F; for(size_t m=n;m--;) r=pi(ty[cl.l[m]],r); thm(cname(c),r,e); } }
      cls.push_back(cl); if(cls.size()!=c+1) die("numbering"); if(on){ auto it=mask.find(c); if(it!=mask.end()) forms(c,it->second); } c++; }
    }
    nextc=c; static U total=0; total+=nhint; if(pi_==np-1&&getenv("SATND_TOTAL")) printf("total %llu hints, %zu constants\n",(unsigned long long)total,cls.size());
    size_t z=endt.find("sat_end "); if(z!=string::npos){ char a[200],b[200]; unsigned long cc; if(sscanf(endt.c_str()+z,"sat_end %199s %199s %lu",a,b,&cc)!=3||cc>=c) die("bad sat_end"); if(cc<firstc) die("sat_end refers to an earlier part");
      E n=dotted(ns+"."+b); /* forall V : iota -> Prop, Not (Inp V) */ E t=typeOf[S+"finish"]; for(int a=0;a<3;a++){ if(ex[t].k!='p') die("prefix: bad finish"); t=ex[t].b; } E vn=str(0,"V"); (void)t; E sv=xname; E arrow=ex[T0].a; xname=vn; E body=app(cst(dotted("Not")),app(inp,bv(0))); E ty_=pi(arrow,body); xname=sv; thm(n,ty_,app(gen("finish"),cst(cname(cc)))); }
    else if(pi_==np-1) die("the last part has no sat_end");
    if(on){ fl(true); int st=pclose(out); bool ok=WIFEXITED(st)&&WEXITSTATUS(st)==0; okAll&=ok; printf("part %d: %llu theorems, %llu axioms, %llu hints, %u expressions: %s\n",pi_,(unsigned long long)nthm,(unsigned long long)nax,(unsigned long long)nhint,ne,ok?"accepted by the command":"COMMAND FAILED"); fflush(stdout); if(!ok) return 1; }
  }
  return okAll?0:1;
}
