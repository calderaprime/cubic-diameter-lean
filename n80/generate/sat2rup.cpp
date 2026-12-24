// sat2rup: the same as sat2rup.py (same options, byte for byte the same files), in C++.
// Memory: about 8 bytes per literal, 4 bytes per hint, 40 bytes per clause of the proof.
//   sat2rup --cnf X.cnf --lrat X.lrat --tags X.tags --vars X.vars --ctors le,red,.. --base MODULE --ns NS --prob P --thm T
//           --out DIR --mod PREFIX [--pkg PACKAGE] [--size 600000] [--rup MODULE] --trimmed
// The proof must be trimmed (lrat-trim; ascii or binary) and consist of unit propagation steps only.
#include <algorithm>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef int32_t I; typedef uint64_t U;
static const int KMAX = 8, THR = 12;
static void die(const string&s){ fprintf(stderr,"%s\n",s.c_str()); exit(1); }
static string slurp(const string&f){ FILE*h=fopen(f.c_str(),"rb"); if(!h) die("cannot read "+f); string s; fseek(h,0,SEEK_END); s.resize(ftell(h)); rewind(h); if(fread(&s[0],1,s.size(),h)!=s.size()) die("cannot read "+f); fclose(h); return s; }
static vector<string> words(const char*a,const char*b){ vector<string> r; while(a<b){ while(a<b&&isspace((unsigned char)*a)) a++; const char*c=a; while(a<b&&!isspace((unsigned char)*a)) a++; if(a>c) r.emplace_back(c,a); } return r; }
static vector<vector<string>> lines(const string&f){ string s=slurp(f); vector<vector<string>> r; size_t i=0; while(i<s.size()){ size_t j=s.find('\n',i); if(j==string::npos) j=s.size(); r.push_back(words(&s[i],&s[0]+j)); i=j+1; } return r; }

static char SYM[91];
static void num(string&o,U x){ while(x>=60){ o+=SYM[60+(x-60)%31]; x=(x-60)/31; } o+=SYM[x]; }
typedef vector<uint32_t> Big;                                   // little endian, for the masks of long clauses
static void num(string&o,Big b){
  for(;;){ while(!b.empty()&&!b.back()) b.pop_back();
    if(b.size()<=1){ num(o,U(b.empty()?0:b[0])); return; }
    int64_t c=60; for(size_t i=0;i<b.size()&&c;i++){ int64_t d=(int64_t)b[i]-c; c=0; if(d<0){ d+=1LL<<32; c=1; } b[i]=d; }
    U r=0; for(size_t i=b.size();i--;){ U v=(r<<32)|b[i]; b[i]=v/31; r=v%31; }
    o+=SYM[60+r]; } }

// clauses 1..m: input clauses, m+1..: derived clauses in the order of the proof
static vector<I> lit, cnt; static vector<U> at;                 // literals without repetitions, uses with that pivot, start
static vector<uint32_t> cnf0;                                   // uses as a false clause
static vector<I> raw; static vector<U> rawat;                   // input clauses as they are
static vector<I> hint; static vector<U> hat;                    // hints of the derived clauses
static I m, L;                                                  // input clauses, derived clauses
static vector<I> stampT, whereT; static I cur=0;                // by literal code: true in step cur; node that made it true (-1: hypothesis)
static inline I code(I l){ return l>0?2*l:-2*l+1; }
static void addClause(vector<I>&c){ at.push_back(lit.size()); static vector<I> seen; static I st=0; st++;
  for(I l:c){ size_t k=code(l); if(seen.size()<=k) seen.resize(k+1000,0); if(seen[k]==st) continue; seen[k]=st; lit.push_back(l); } }
struct Node { I x, p; int pos; };                                // clause, pivot (0: none), position of the pivot
static vector<Node> N;
static vector<I> argn; static vector<U> argat; static vector<char> keep; static vector<I> stk;
// unit propagation for derived clause number c through its hints; N gets the nodes the conflict needs
static void replay(I c){
  cur++; N.clear(); argn.clear(); argat.assign(1,0);
  for(U k=at[c];k<at[c+1];k++){ I o=code(-lit[k]); stampT[o]=cur; whereT[o]=-1; }
  bool done=false;
  for(U k=hat[c-m-1];k<hat[c-m];k++){ I x=hint[k], un=0; int pos=-1; size_t a0=argn.size();
    for(U q=at[x];q<at[x+1];q++){ I l=lit[q], o=code(-l);
      if(stampT[o]!=cur){ if(un&&un!=l) die("hint "+to_string(x)+" is not a unit clause"); un=l; pos=q-at[x]; }
      else if(whereT[o]>=0) argn.push_back(whereT[o]); }
    if(!un){ N.push_back({x,0,-1}); argat.push_back(argn.size()); done=true; break; }
    if(stampT[code(un)]==cur){ argn.resize(a0); continue; }
    N.push_back({x,un,pos}); argat.push_back(argn.size()); stampT[code(un)]=cur; whereT[code(un)]=N.size()-1; }
  if(!done) die("no conflict at the end of the hints");
  keep.assign(N.size(),0); stk.assign(1,N.size()-1);
  while(!stk.empty()){ I i=stk.back(); stk.pop_back(); if(keep[i]) continue; keep[i]=1; for(U k=argat[i];k<argat[i+1];k++) if(!keep[argn[k]]) stk.push_back(argn[k]); }
  size_t j=0; for(size_t i=0;i<N.size();i++) if(keep[i]) N[j++]=N[i]; N.resize(j);
}
struct Step { char k; vector<I> c; I p; vector<I> h; };          // 'l': literals, pivot, clauses (negative: raw form); 'i': literals, family, clause
template<class K> struct Counter { unordered_map<K,I> ix; vector<pair<K,I>> v; void add(K k){ auto r=ix.emplace(k,v.size()); if(r.second) v.push_back({k,1}); else v[r.first->second].second++; }
  void sort(){ stable_sort(v.begin(),v.end(),[](const pair<K,I>&a,const pair<K,I>&b){return a.second>b.second;}); } };
static map<string,string> A;
static vector<vector<string>> tags, vs; static vector<string> ctors;
static vector<I> cst, cstraw, piv, gv; static I ngv=0, nc=0, np=0; static U sChars=0,sHints=0,sInputs=0,sSolved=0;
static unordered_set<U> solvedS;
struct Part { vector<Step> steps; U hints=0; I start=0; vector<string> famn; unordered_map<string,I> fams; unordered_set<I> newv; U solved=0; unordered_map<I,Big> mask; Counter<I> use; } P;
static void flush(const string&end){
  Counter<I> c; for(auto&s:P.steps) for(I l:s.c) c.add(abs(l)); for(auto&s:P.steps) if(s.k=='l'&&s.p) c.add(abs(s.p)); c.sort();
  static vector<I> loc; loc.assign(vs.size()+1,0); for(size_t i=0;i<c.v.size();i++) loc[c.v[i].first]=i;
  auto cd=[&](I l){ return (U)(2*loc[abs(l)]+(l<0)); };
  string o; num(o,U(c.v.size()));
  for(auto&e:c.v){ I v=e.first; if(gv[v]>=0){ num(o,U(gv[v])); num(o,U(0)); continue; } gv[v]=ngv++; auto&t=vs[v-1]; num(o,U(gv[v])); num(o,U(1));
    auto k=find(ctors.begin(),ctors.end(),t[0]); if(k==ctors.end()) die("unknown constructor "+t[0]); num(o,U(k-ctors.begin())); for(size_t i=1;i<t.size();i++) num(o,strtoull(t[i].c_str(),0,10)); }
  P.use.sort(); unordered_map<I,I> pos; for(size_t i=0;i<P.use.v.size();i++) pos[P.use.v[i].first]=i;
  num(o,U(P.start)); num(o,U(P.use.v.size()));
  for(auto&e:P.use.v){ I x=e.first; I d=(x<0?cstraw[-x]:cst[x])-P.start; num(o,d>=0?U(2*(int64_t)d):U(2*(-1-(int64_t)d)+1)); auto k=P.mask.find(x); if(k==P.mask.end()) num(o,U(0)); else num(o,k->second); }
  for(auto&s:P.steps){
    if(s.k=='l'){ num(o,U(2*s.h.size()+1)); num(o,U(s.c.size())); for(I l:s.c) num(o,cd(l)); num(o,s.p?cd(s.p)+1:U(0)); for(I x:s.h) num(o,U(pos[x])); }
    else { num(o,U(2*s.p)); num(o,U(s.c.size())); for(I l:s.c) num(o,cd(l)); auto&t=tags[s.h[0]-1]; for(size_t i=1;i<t.size();i++) num(o,strtoull(t[i].c_str(),0,10)); } }
  sChars+=o.size(); sHints+=P.hints;
  string pre=A.count("pkg")?A["pkg"]+".":A["base"].find('.')!=string::npos?A["base"].substr(0,A["base"].rfind('.'))+".":"";
  string imp=np==0?A["base"]:pre+A["mod"]+to_string(np-1);
  string f=A["out"]+"/"+A["mod"]+to_string(np)+".lean"; FILE*w=fopen(f.c_str(),"wb"); if(!w) die("cannot write "+f);
  string fl; for(size_t i=0;i<P.famn.size();i++) fl+=(i?", ":"")+P.famn[i];
  fprintf(w,"module\n\npublic import %s\nimport %s\n\n/-! Generated by sat2rup.py (part %d): derived clauses of a refutation, checked by the kernel. -/\n\npublic section\n\nnamespace %s\n\n",imp.c_str(),A["rup"].c_str(),np,A["ns"].c_str());
  fprintf(w,"sat_rup %s [%s] \"",A["prob"].c_str(),fl.c_str());
  for(size_t i=0;i<o.size();i+=4000){ if(i) fputc('\n',w); fwrite(&o[i],1,min<size_t>(4000,o.size()-i),w); }
  fprintf(w,"\"\n%s\nend %s\n",end.c_str(),A["ns"].c_str()); if(fclose(w)) die("cannot write "+f);
  P=Part(); P.start=nc; np++;
}
static I step(Step&&s){ for(I l:s.c) if(gv[abs(l)]<0) P.newv.insert(abs(l)); if(s.k=='l'&&s.p&&gv[abs(s.p)]<0) P.newv.insert(abs(s.p)); P.steps.push_back(move(s)); return nc++; }
static void use(I x,I p,int pos){
  if(cst[x]<0){ auto&t=tags[x-1]; sInputs++; auto r=P.fams.emplace(t[0],P.famn.size()); if(r.second) P.famn.push_back(t[0]);
    vector<I> rw(raw.begin()+rawat[x-1],raw.begin()+rawat[x]); size_t n=rw.size(); I k=step({'i',move(rw),r.first->second,{x}});
    if(n!=at[x+1]-at[x]){ if(cstraw.size()<=(size_t)x) cstraw.resize(m+1,-1); cstraw[x]=k; P.use.add(-x); k=step({'l',vector<I>(lit.begin()+at[x],lit.begin()+at[x+1]),0,{-x}}); }
    cst[x]=k; }
  P.use.add(x);
  bool dir=x>m&&piv[x-m]; U len=at[x+1]-at[x];
  if(p&&!dir&&(len>(U)KMAX||cnt[at[x]+pos]>=THR)){ Big&b=P.mask[x]; if(b.size()<=(size_t)pos/32) b.resize(pos/32+1,0); b[pos/32]|=1u<<(pos%32);
    if(solvedS.insert(at[x]+pos).second){ P.solved++; sSolved++; } }
}
int main(int ac,char**av){
  { int k=0; for(int c=35;c<127;c++) if(c!=92) SYM[k++]=c; }
  bool trimmed=false; for(int i=1;i<ac;i++){ string a=av[i]; if(a.rfind("--",0)) die("unexpected "+a); if(a=="--trimmed"){ trimmed=true; continue; } if(i+1>=ac) die("value missing"); A[a.substr(2)]=av[++i]; }
  for(auto k:{"cnf","lrat","tags","vars","ctors","base","ns","prob","thm","out","mod"}) if(!A.count(k)) die(string("missing --")+k);
  if(!trimmed) die("the proof must be trimmed: lrat-trim, then --trimmed");
  if(!A.count("rup")) A["rup"]="LeapsInBounds.Proofs.SatKernelRup"; U size=A.count("size")?strtoull(A["size"].c_str(),0,10):600000;
  { string s=A["ctors"]; size_t i=0; for(;;){ size_t j=s.find(',',i); ctors.push_back(s.substr(i,j==string::npos?j:j-i)); if(j==string::npos) break; i=j+1; } }
  tags=lines(A["tags"]); vs=lines(A["vars"]);
  at.push_back(0); rawat.push_back(0);                          // no clause 0
  { string s=slurp(A["cnf"]); vector<I> c; size_t i=0; while(i<s.size()){ size_t j=s.find('\n',i); if(j==string::npos) j=s.size(); if(s[i]!='p'&&s[i]!='c'){ const char*q=&s[i],*e=&s[0]+j;
      while(q<e){ while(q<e&&isspace((unsigned char)*q)) q++; if(q>=e) break; char*z; long v=strtol(q,&z,10); if(z==q) die("bad CNF"); q=z; if(v){ if(labs(v)>(long)vs.size()) die("variable without a name"); c.push_back(v); } else { raw.insert(raw.end(),c.begin(),c.end()); rawat.push_back(raw.size()); addClause(c); c.clear(); } } } i=j+1; } }
  m=rawat.size()-1; if(tags.size()!=(size_t)m) die("tags: wrong number of lines");
  // the proof
  { FILE*h=fopen(A["lrat"].c_str(),"rb"); if(!h) die("cannot read the proof"); static char buf[1<<20]; setvbuf(h,buf,_IOFBF,sizeof buf);
    unordered_map<I,I> small; vector<I> idx; auto name=[&](int64_t x)->I{ if(x<=0||(size_t)x>=idx.size()||!idx[x]) die("RAT step or unknown clause "+to_string(x)); return idx[x]; };
    idx.resize(m+1); for(I i=1;i<=m;i++) idx[i]=i; hat.push_back(0);
    int c0=getc(h); ungetc(c0,h); bool bin=c0=='a'; bool ended=false; vector<I> c;
    auto rdA=[&](int64_t&v)->bool{ int c=getc_unlocked(h); while(c==' ') c=getc_unlocked(h); if(c=='\n'||c==EOF) return false; bool neg=c=='-'; if(neg) c=getc_unlocked(h); if(c=='d'){ while(c!='\n'&&c!=EOF) c=getc_unlocked(h); return false; } if(c<'0'||c>'9') die("bad proof"); v=0; while(c>='0'&&c<='9'){ v=10*v+c-'0'; c=getc_unlocked(h); } if(neg) v=-v; ungetc(c,h); return true; };
    auto rdB=[&]()->int64_t{ U v=0; int sh=0,c; do{ c=getc_unlocked(h); if(c==EOF) die("the proof is cut"); v|=U(c&127)<<sh; sh+=7; }while(c&128); return (v&1)?-(int64_t)(v>>1):(int64_t)(v>>1); };
    while(!ended){ int64_t id,v; c.clear();
      if(bin){ int k=getc_unlocked(h); if(k==EOF) break; if(k=='d'){ while(rdB()); continue; } if(k!='a') die("bad proof"); id=rdB(); while((v=rdB())) c.push_back(v); while((v=rdB())) hint.push_back(name(v)); }
      else { int k=getc_unlocked(h); if(k==EOF) break; if(k=='\n') continue; ungetc(k,h); if(!rdA(id)) continue; bool del=false; for(;;){ int q=getc_unlocked(h); while(q==' ') q=getc_unlocked(h); if(q=='d'){ while(q!='\n'&&q!=EOF) q=getc_unlocked(h); del=true; break; } ungetc(q,h); if(!rdA(v)) die("bad proof"); if(!v) break; c.push_back(v); }
        if(del) continue; for(;;){ if(!rdA(v)) die("bad proof"); if(!v) break; hint.push_back(name(v)); } }
      if(id<=m) die("clause number of a derived clause is too small"); for(I l:c) if(labs(l)>(long)vs.size()) die("variable without a name");
      addClause(c); if((size_t)id>=idx.size()) idx.resize(id+id/4+1000,0); idx[id]=at.size()-1; hat.push_back(hint.size()); ended=c.empty(); }
    fclose(h); if(!ended) die("the proof does not end with the empty clause"); }
  at.push_back(lit.size()); L=at.size()-2-m; lit.shrink_to_fit(); hint.shrink_to_fit();
  cnt.assign(lit.size(),0); cnf0.assign(m+L+1,0); stampT.assign(2*vs.size()+2,0); whereT.assign(2*vs.size()+2,0);
  // first pass: which hints are needed, how often a clause is used with which pivot
  { U w=0; for(I i=1;i<=L;i++){ replay(m+i); U b=w; for(auto&n:N){ if(n.p) cnt[at[n.x]+n.pos]++; else cnf0[n.x]++; hint[w++]=n.x; } hat[i-1]=b; } hat[L]=w; }   // the kept hints move to the front
  piv.assign(L+1,0);                                            // position + 1 of the only pivot a derived clause is used with
  for(I i=1;i<=L;i++){ int k=cnf0[m+i]>0, p=0; for(U q=at[m+i];q<at[m+i+1];q++) if(cnt[q]>0){ k++; p=q-at[m+i]+1; } if(k==1&&p) piv[i]=p; }
  cst.assign(m+L+1,-1); gv.assign(vs.size()+1,-1);
  vector<I> todo(piv); fill(piv.begin(),piv.end(),0);           // piv is set when the clause has been made
  for(I i=1;i<=L;i++){ I c=m+i;
    if(P.hints+10*(nc-P.start+P.solved)+30*P.newv.size()>=size) flush("");
    replay(c); vector<Node> K(N); for(auto&n:K) use(n.x,n.p,n.pos);
    Step s; s.k='l'; s.p=0; U pq=todo[i]?at[c]+todo[i]-1:~U(0); for(U q=at[c];q<at[c+1];q++) if(q==pq) s.p=lit[q]; else s.c.push_back(lit[q]);
    for(auto&n:K) s.h.push_back(n.x);
    cst[c]=step(move(s)); piv[i]=todo[i]; P.hints+=K.size(); }
  flush("\nsat_end "+A["prob"]+" "+A["thm"]+" "+to_string(cst[m+L])+"\n");
  printf("%d parts, %d derived clauses, %llu hints, %llu input clauses, %llu solved forms, %d constants, %llu characters\n",np,L,(unsigned long long)sHints,(unsigned long long)sInputs,(unsigned long long)sSolved,nc,(unsigned long long)sChars);
}
