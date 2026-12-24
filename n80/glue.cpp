// glue: which statements does a stream (Lean export format) assume, and which does it prove?
//   glue digest FILE [-axiom NAMES] < stream > stream     copies the stream and writes one record per declaration to FILE
//       -axiom NAMES: theorems whose names are in the file NAMES are passed on as axioms (their proofs are checked in other streams)
//   glue check [-o FILE] ITEM ...                               ITEM = digest file, or "=" (end of a refutation: forget its clauses), or "+NAME"
//       checks the digests in order (see `check` below); prints a summary; exit status 0 only if everything fits.
// Statements are compared through 128-bit hashes of the declarations: full names, universe parameters, types, and for everything except
// theorems and axioms also the contents (values, constructors, recursor rules, ...). Binder names and binder kinds are ignored.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef unsigned __int128 H; typedef uint64_t U;
[[noreturn]] static void die(const string&s){ fprintf(stderr,"glue: %s\n",s.c_str()); exit(1); }
// ---- hash: two independent multiply-xor chains over 64-bit words, finished by a mixer
static inline U mix(U x){ x^=x>>30; x*=0xBF58476D1CE4E5B9ULL; x^=x>>27; x*=0x94D049BB133111EBULL; return x^(x>>31); }
struct Hs { U a=0x243F6A8885A308D3ULL,b=0x13198A2E03707344ULL; int n=0;
  Hs&u(U x){ unsigned __int128 p=(unsigned __int128)(a^x)*0x9E3779B97F4A7C15ULL; a=(U)p^(U)(p>>64)^0xA0761D6478BD642FULL; b=mix(b+mix(x^0xE7037ED1A0B428DBULL)+0x9E3779B97F4A7C15ULL); n++; return *this; }
  Hs&h(H x){ return u((U)x).u((U)(x>>64)); } Hs&s(const string&t){ u(t.size()); for(size_t i=0;i<t.size();i+=8){ U w=0; memcpy(&w,t.data()+i,min<size_t>(8,t.size()-i)); u(w); } return *this; }
  H end(){ u(n); return (H)mix(a+b)<<64|mix(b^(a<<1|a>>63)); } };
// ---- JSON, for one line
struct J { char k=0; string s; vector<J> a; vector<pair<string,J>> o; const J*f(const char*x)const{ for(auto&p:o) if(p.first==x) return &p.second; return 0; } const J&operator[](const char*x)const{ auto p=f(x); if(!p) die(string("no field ")+x); return *p; }
  U n()const{ if(k!='n'||s.empty()) die("number expected"); U v=0; for(char c:s){ if(c<'0'||c>'9') die("number expected"); v=10*v+c-'0'; } return v; } };
static J json(const char*&p,int d=0){ if(d>40) die("bad JSON"); J j; if(*p=='{'){ j.k='o'; p++; if(*p=='}'){ p++; return j; } for(;;){ J key=json(p,d+1); if(key.k!='s'||*p!=':') die("bad JSON"); p++; if(j.f(key.s.c_str())) die("double field"); j.o.emplace_back(key.s,json(p,d+1)); if(*p==','){ p++; continue; } if(*p!='}') die("bad JSON"); p++; return j; } }
  if(*p=='['){ j.k='a'; p++; if(*p==']'){ p++; return j; } for(;;){ j.a.push_back(json(p,d+1)); if(*p==','){ p++; continue; } if(*p!=']') die("bad JSON"); p++; return j; } }
  if(*p=='"'){ j.k='s'; p++; while(*p!='"'){ if(!*p) die("bad JSON"); if(*p=='\\') j.s+=*p++; j.s+=*p++; } p++; return j; }
  j.k='n'; while(*p&&!strchr(",}]:\"{[ ",*p)) j.s+=*p++; if(j.s.empty()) die("bad JSON"); return j; }

struct Rec { H name,hash; char kind; char ref; uint32_t count; }; // kind: A axiom, T theorem, D anything else; ref: 1 = a standard axiom, 2 = the name ends in a number
static vector<H> N,L,X; static vector<string> NM; static vector<char> isnum;   // names (hash, text, ends in a number), levels, expressions
static H nh(U i){ if(i>=N.size()) die("unknown name"); return N[i]; } static H lh(U i){ if(i>=L.size()) die("unknown level"); return L[i]; } static H xh(U i){ if(i>=X.size()) die("unknown expression"); return X[i]; }
// everything that a declaration says, with names, levels and expressions replaced by their hashes; `field` tells which numbers are references
static void content(Hs&h,const J&j,const string&field){
  static const set<string> names={"name","all","ctors","induct","levelParams","ctor"}, exprs={"type","value","rhs"};
  if(j.k=='o'){ vector<pair<string,const J*>> v; for(auto&p:j.o) v.push_back({p.first,&p.second}); sort(v.begin(),v.end(),[](auto&a,auto&b){return a.first<b.first;}); h.u('o').u(v.size()); for(auto&p:v){ h.s(p.first); content(h,*p.second,p.first); } }
  else if(j.k=='a'){ h.u('a').u(j.a.size()); for(auto&x:j.a) content(h,x,field); }
  else if(j.k=='s') h.u('s').s(j.s);
  else if(j.s=="true"||j.s=="false") h.u(j.s=="true"?1:0);
  else if(names.count(field)) h.u('N').h(nh(j.n())); else if(exprs.count(field)) h.u('E').h(xh(j.n()));
  else { static const set<string> plain={"cidx","numParams","numFields","numIndices","numMotives","numMinors","numNested","nfields","regular"}; if(!plain.count(field)) die("unknown field "+field); h.u('n').u(j.n()); } }
static H stmt(const J&d){ Hs h; h.u(77).u(d["levelParams"].a.size()); for(auto&x:d["levelParams"].a) h.h(nh(x.n())); h.h(xh(d["type"].n())); return h.end(); }

static int digest(int ac,char**av){
  string file=av[2]; set<string> asAx; for(int i=3;i<ac;i++) if(!strcmp(av[i],"-axiom")&&i+1<ac){ FILE*f=fopen(av[++i],"r"); if(!f) die("no list of axioms"); char b[4000]; while(fgets(b,sizeof b,f)){ b[strcspn(b,"\n")]=0; if(*b) asAx.insert(b); } fclose(f); } else die("unknown option");
  FILE*g=fopen(file.c_str(),"wb"); if(!g) die("cannot write "+file); static char ob[1<<20],ib[1<<20]; setvbuf(stdout,ob,_IOFBF,sizeof ob); setvbuf(stdin,ib,_IOFBF,sizeof ib);
  N.push_back(Hs().u(1).end()); NM.push_back(""); isnum.push_back(0); L.push_back(Hs().u(2).end()); char*b=0; size_t cap=0; ssize_t len; U line=0; set<H> seen; set<string> used;
  while((len=getline(&b,&cap,stdin))>0){ line++; if(b[len-1]!='\n') die("the stream is cut"); b[len-1]=0; bool pass=true;
    // the frequent lines first
    U f,a,i; int e=0; if(b[2]=='a'&&b[3]=='p'&&sscanf(b,"{\"app\":{\"arg\":%lu,\"fn\":%lu},\"ie\":%lu}%n",&a,&f,&i,&e)==3&&e==len-1){ if(i!=X.size()) die("expressions out of order"); X.push_back(Hs().u(10).h(xh(f)).h(xh(a)).end()); }
    else { const char*p=b; J o=json(p); if(*p) die("bad line "+to_string(line));
      if(auto n=o.f("in")){ if(n->n()!=N.size()) die("names out of order"); H h; string t; if(auto s=o.f("str")){ h=Hs().u(3).h(nh((*s)["pre"].n())).s((*s)["str"].s).end(); t=NM[(*s)["pre"].n()]; t+=(t.empty()?"":".")+(*s)["str"].s; } else { auto&s2=o["num"]; h=Hs().u(4).h(nh(s2["pre"].n())).u(s2["i"].n()).end(); t=NM[s2["pre"].n()]; t+=(t.empty()?"":".")+s2["i"].s; } N.push_back(h); NM.push_back(t); isnum.push_back(!o.f("str")); }
      else if(auto n=o.f("il")){ if(n->n()!=L.size()) die("levels out of order"); H h; if(auto s=o.f("succ")) h=Hs().u(5).h(lh(s->n())).end(); else if(auto s=o.f("max")){ if(s->a.size()!=2) die("bad level"); h=Hs().u(6).h(lh(s->a[0].n())).h(lh(s->a[1].n())).end(); } else if(auto s=o.f("imax")){ if(s->a.size()!=2) die("bad level"); h=Hs().u(7).h(lh(s->a[0].n())).h(lh(s->a[1].n())).end(); } else h=Hs().u(8).h(nh(o["param"].n())).end(); L.push_back(h); }
      else if(auto n=o.f("ie")){ if(n->n()!=X.size()) die("expressions out of order"); H h; const J*s; 
        if((s=o.f("app"))) h=Hs().u(10).h(xh((*s)["fn"].n())).h(xh((*s)["arg"].n())).end();
        else if((s=o.f("bvar"))) h=Hs().u(11).u(s->n()).end(); else if((s=o.f("sort"))) h=Hs().u(12).h(lh(s->n())).end();
        else if((s=o.f("const"))){ Hs q; q.u(13).h(nh((*s)["name"].n())).u((*s)["us"].a.size()); for(auto&x:(*s)["us"].a) q.h(lh(x.n())); h=q.end(); }
        else if((s=o.f("lam"))) h=Hs().u(14).h(xh((*s)["type"].n())).h(xh((*s)["body"].n())).end(); else if((s=o.f("forallE"))) h=Hs().u(15).h(xh((*s)["type"].n())).h(xh((*s)["body"].n())).end();
        else if((s=o.f("letE"))) h=Hs().u(16).h(xh((*s)["type"].n())).h(xh((*s)["value"].n())).h(xh((*s)["body"].n())).end();
        else if((s=o.f("proj"))) h=Hs().u(17).h(nh((*s)["typeName"].n())).u((*s)["idx"].n()).h(xh((*s)["struct"].n())).end();
        else if((s=o.f("natVal"))) h=Hs().u(18).s(s->s).end(); else if((s=o.f("strVal"))) h=Hs().u(19).s(s->s).end(); else die("unknown expression, line "+to_string(line)); X.push_back(h); }
      else if(o.f("meta")){ if(line!=1) die("header in the middle"); }
      else { if(o.o.size()!=1) die("unknown line "+to_string(line)); string k=o.o[0].first; const J&d=o.o[0].second; vector<Rec> rs;
        auto put=[&](U n,H h,char kind,uint32_t c){ if(n>=N.size()) die("unknown name"); Rec r; memset(&r,0,sizeof r); r.name=N[n]; r.hash=h; r.kind=kind; r.count=c; const string&t=NM[n]; r.ref=(t=="propext"||t=="Classical.choice"||t=="Quot.sound")|2*isnum[n]; if(!seen.insert(r.name).second) die("declared twice: "+t); rs.push_back(r); };
        if(k=="axiom"){ if(d["isUnsafe"].s!="false") die("unsafe axiom"); put(d["name"].n(),stmt(d),'A',1); }
        else if(k=="thm"){ U n=d["name"].n(); if(n<NM.size()&&asAx.count(NM[n])){ put(n,stmt(d),'A',1); used.insert(NM[n]); pass=false; string t="{\"axiom\":{\"isUnsafe\":false,\"levelParams\":["; for(size_t q=0;q<d["levelParams"].a.size();q++) t+=(q?",":"")+d["levelParams"].a[q].s; t+="],\"name\":"+d["name"].s+",\"type\":"+d["type"].s+"}}\n"; fputs(t.c_str(),stdout); } else put(n,stmt(d),'T',1); }
        else if(k=="def"||k=="opaque"||k=="quot"){ if(d.f("safety")&&d["safety"].s!="safe") die("not safe"); if(d.f("isUnsafe")&&d["isUnsafe"].s!="false") die("not safe"); Hs h; h.s(k); content(h,d,""); put(d["name"].n(),h.end(),'D',1); }
        else if(k=="inductive"){ Hs h; h.s(k); content(h,d,""); H x=h.end(); for(auto part:{"types","ctors","recs"}) for(auto&t:d[part].a) put(t["name"].n(),x,'D',1); }
        else die("unknown declaration "+k); fwrite(rs.data(),sizeof(Rec),rs.size(),g); } }
    if(pass){ b[len-1]='\n'; if(fwrite(b,1,len,stdout)!=(size_t)len) die("cannot write"); } }
  for(auto&s:asAx) if(!used.count(s)) fprintf(stderr,"glue: note: %s does not occur\n",s.c_str());
  if(fflush(stdout)||fclose(g)) die("cannot write"); 
  fprintf(stderr,"glue: %zu constants\n",seen.size()); return 0; }

// Rules: (1) an axiom is one of the three standard ones or was proved by an earlier digest with the same statement; (2) a name means the same
// everywhere: definitions and inductive types have the same contents, theorems and axioms the same statement. After "=" (end of a refutation) the names
// that end in a number (its clauses and variables) are forgotten. "+NAME": this must have been proved by now.
// "-o FILE": what is left at the end, as a digest (for a later check together with others).
// `glue same A B NAME ...`: every constant of digest A is in digest B with the same contents, except sorryAx; NAME is a theorem in B.
static H nameHash(const string&w){ H h=Hs().u(1).end(); size_t p=0; for(;;){ size_t q=w.find('.',p); h=Hs().u(3).h(h).s(w.substr(p,q==string::npos?q:q-p)).end(); if(q==string::npos) return h; p=q+1; } }
struct V { H hash; char kind; };
static int check(int ac,char**av){
  map<H,V> M; U files=0,ax=0,recs=0,named=0; vector<H> local; set<H> stds; string save;
  for(int i=2;i<ac;i++){ string a=av[i];
    if(a=="-o"&&i+1<ac){ save=av[++i]; continue; }
    if(a=="="){ for(H n:local) M.erase(n); local.clear(); continue; }
    if(a[0]=='+'){ auto k=M.find(nameHash(a.substr(1))); if(k==M.end()||k->second.kind!='T') die("not proved: "+a.substr(1)); named++; continue; }
    FILE*f=fopen(a.c_str(),"rb"); if(!f) die("cannot read "+a); files++; Rec r; vector<Rec> add; size_t n;
    while((n=fread(&r,1,sizeof r,f))==sizeof r){ recs++; auto k=M.find(r.name);
      if(k!=M.end()&&((k->second.kind=='D')!=(r.kind=='D')||k->second.hash!=r.hash)) die(a+": a constant differs from an earlier one of the same name");
      if(r.kind=='A'){ ax++; if(r.ref&1) stds.insert(r.name); else if(k==M.end()||k->second.kind!='T') die(a+": an axiom that no earlier stream proves"); }
      if(k==M.end()) add.push_back(r); }
    if(n||!feof(f)) die("cannot read "+a); fclose(f); for(auto&x:add){ M[x.name]={x.hash,x.kind}; if(x.ref&2) local.push_back(x.name); } }
  if(!save.empty()){ for(H n:local) M.erase(n); string t=save+".tmp"; FILE*f=fopen(t.c_str(),"wb"); if(!f) die("cannot write"); for(auto&x:M){ Rec r; memset(&r,0,sizeof r); r.name=x.first; r.hash=x.second.hash; r.kind=x.second.kind; r.ref=stds.count(x.first)?1:0; r.count=1; if(fwrite(&r,sizeof r,1,f)!=1) die("cannot write"); } if(fclose(f)||rename(t.c_str(),save.c_str())) die("cannot write"); }
  printf("%llu digests, %llu records, %llu axioms: %zu standard ones, the others proved by earlier streams with the same statement; %llu theorems asked for\n",(unsigned long long)files,(unsigned long long)recs,(unsigned long long)ax,stds.size(),(unsigned long long)named); return 0; }
static int same(int ac,char**av){
  map<H,V> M; Rec r; FILE*f=fopen(av[3],"rb"); if(!f) die("cannot read"); while(fread(&r,sizeof r,1,f)==1) M[r.name]={r.hash,r.kind}; fclose(f); set<H> want; H so=nameHash("sorryAx"); for(int i=4;i<ac;i++) want.insert(nameHash(av[i])); size_t n=0,found=0;
  if(!(f=fopen(av[2],"rb"))) die("cannot read"); while(fread(&r,sizeof r,1,f)==1){ n++; if(r.name==so) continue; auto k=M.find(r.name); if(k==M.end()) die("a constant of the first digest is missing in the second"); if((k->second.kind=='D')!=(r.kind=='D')||k->second.hash!=r.hash) die("a constant differs"); if(want.count(r.name)){ if(k->second.kind!='T') die("not proved"); found++; } else if(k->second.kind=='A'&&!(r.ref&1)) die("an axiom"); }
  if(found!=want.size()||want.empty()) die("a theorem asked for is missing"); printf("%zu constants agree, %zu theorems with the same statement\n",n,found); return 0; }
int main(int ac,char**av){ if(ac>=3&&!strcmp(av[1],"digest")) return digest(ac,av); if(ac>=3&&!strcmp(av[1],"check")) return check(ac,av); if(ac>=5&&!strcmp(av[1],"same")) return same(ac,av); die("usage: glue digest FILE [-axiom NAMES] | glue check ITEM ..."); }
