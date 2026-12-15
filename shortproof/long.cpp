// Independent check of q=0 and q=1 above physical perimeter ten.
// The only shared inputs are the direct token graph and its potential.
#include "../proof/walks.hpp"

namespace long_physical {
using namespace cover;
using VI=vector<int>;
using Num=uint32_t;
struct A{ int x,y;Num w;};
struct E{ int x,y,g,i,j;Num w;};
struct Graph{
 const Walks&w;
 const Model&m;
 const Group&G;
 int n,s;
 vector<vector<A>> C;
 vector<E>T;
 Num limit;
 VI mask,h,k;
 Graph(const Walks&walk):w(walk),m(w.m),G(m.group),n(m.types),s(w.pre),C(n),limit(2*m.D),mask(n),h(n),k(n){
  check(w.pre*2==w.vertices && 0<s && s<200000,"split state counts");
  check(w.cap>0 && w.cap<(Cost(1)<<32) && w.cap==limit && w.gamma>0,"cost dimensions");
  for(int i=0;i<n;i++){
   auto&msg=m.disk[i].side[0];h[i]=msg.blank;k[i]=int(msg.marks.size());
   check(h[i]<=2,"wide blank sector");
   if(m.disk[i].bank()){
    check(k[i]>=3,"short bank");
    for(int r:{1,2}){
     auto& marks=m.disk[i].side[r].marks;
     check(std::set<int>(marks.begin(),marks.end()).size()<marks.size(),"eligible new phase");
    }
   }
   for(int x:msg.marks)mask[i]|=1<<x;
   if(std::popcount(unsigned(mask[i]))!=k[i])mask[i]=-1;
  }
  for(auto&e:w.edges){
   int i=w.type[e.u];
   if(mask[i]<0)continue;
   if(e.number>=0){
    check(w.type[e.v]==i && e.u<s && e.v>=s,"angle endpoints");
    Cost c=w.charge(e,0);
    check(c>=w.gamma&&c<limit,"corner fee");
    C[i].push_back({e.u,e.v-s,Num(c)});
   }else{
    check(e.v<s && e.u>=s,"transfer endpoints");
    int j=w.type[e.v];
    if(mask[j]<0)continue;
    int g=G.product[m.disk[i].side[0].exit][w.frame(e,0)];
    if(mask[i]&G.mask[g][mask[j]])continue;
    check(e.lower>=0&&e.lower<limit,"transfer fee");
    T.push_back({e.u-s,e.v,g,i,j,Num(e.lower)});
   }
  }
  count();
 }
 // Empty faces. For every zero-mark traversal show 11 times its
 // reduced price is at least 2D times the number of unmarked letters.
 void empty() const {
  vector<Cost> p(s),q(s);
  for(int step=0;step<40;step++){
   bool changed=false;
   for(int i=0;i<n;i++) if(!mask[i]) for(auto c:C[i]){
    Cost z=p[c.x]+11*Cost(c.w)-Cost(limit)*h[i];
    if(q[c.y]>z){q[c.y]=z;changed=true;}
   }
   for(auto e:T) if(!mask[e.i]&&!mask[e.j]){
    Cost z=q[e.x]+11*Cost(e.w);
    if(p[e.y]>z){p[e.y]=z;changed=true;}
   }
   if(!changed)break;
  }
  for(int i=0;i<n;i++) if(!mask[i]) for(auto c:C[i])
   check(p[c.x]+11*Cost(c.w)-Cost(limit)*h[i]>=q[c.y],"empty corner");
  for(auto e:T) if(!mask[e.i]&&!mask[e.j])
   check(q[e.x]+11*Cost(e.w)>=p[e.y],"empty transfer");
  cout<<"Empty faces passed."<<endl;
 }
 int count(){
  int n=0;for(auto&v:C)n+=v.size();
  cout<<"angles "<<n<<" links "<<T.size()<<" elapsed "<<elapsed()<<endl;return n;
 }
};
using Table=vector<vector<Num>>;
// The demand encodes the set R of marks left after the current angle
// and b more blanks required. U includes this angle, V starts beyond it.
// Forward walks terminate after a transfer. Reverse walks can stop
// after an angle. This convention omits one transfer in the reverse bound.
struct Need {
 Table U,V;
 const Graph& a;
 bool rev;
 inline int idx(int R,int b)const{return 64*b+R;}
 Need(const Graph&g,bool back):U(384,vector<Num>(g.s,g.limit)),V(384,vector<Num>(g.s,g.limit)),a(g),rev(back) {
  if(rev)std::fill(V[0].begin(),V[0].end(),0);
  else for(auto&e:a.T)V[0][e.x]=min(V[0][e.x],e.w);
 }
 void build(bool verify=false){
  vector<VI> group(7);
  for(int R=0;R<64;R++)group[std::popcount(unsigned(R))].push_back(R);
  for(int wt=0;wt<=6;wt++){
   auto&masks=group[wt];
   int steps=0;
   for(int b=0;b<=5;b++){
    auto A=[&](bool dynamic){
     bool changed=false;
     for(int i=0;i<a.n;i++){
      if(a.mask[i]<0||a.C[i].empty())continue;
      if((!a.mask[i]&&(!b||!a.h[i]))!=dynamic)continue;
      for(int R:masks) {
       if(R&a.mask[i])continue;
       auto&v=V[idx(R,b)];auto&u=U[idx(R,b)];
       if(!rev){for(auto h:a.C[i]){
        Cost val=Cost(h.w)+v[h.y];if(val<u[h.x]){u[h.x]=val;changed=true;}
       }}else{for(auto h:a.C[i]){
        Cost val=Cost(h.w)+v[h.x];if(val<u[h.y]){u[h.y]=val;changed=true;}
       }}
      }
     }
     return changed;
    };
    auto T=[&](bool dynamic) {
     bool changed=false;
     for(auto e:a.T){
      int i=rev?e.j:e.i, j=rev?e.i:e.j;
      if((!a.mask[j]&&(!b||!a.h[j]))!=dynamic)continue;
      int g=rev?e.g:a.G.inverse[e.g];
      int q=rev?e.y:e.x,r=rev?e.x:e.y;
      int t=max(0,b-a.h[j]);
      for(int R:masks) {
       if(R&a.mask[i])continue;
       int S=a.G.mask[g][R];
       if((S&a.mask[j])!=a.mask[j])continue;
       Num&z=V[idx(R,b)][q];
       Cost val=Cost(e.w)+U[idx(S^a.mask[j],t)][r];
       if(val<z){z=val;changed=true;}
      }
     }
     return changed;
    };
    // Recheck both systems of inequalities after every layer is built.
    // This verification pass does not rely on the order of the solver.
    if(verify){
     check(!A(false)&&!A(true)&&!T(false)&&!T(true),"failed suffix potential");
     continue;
    }
    T(false);
    while(A(true)&&T(true))steps++;
    A(false);
   }
   if(!verify) cout<<"side "<<rev<<" wt "<<wt<<" dyn "<<steps<<" time "<<elapsed()<<endl;
  }
 }
};
// Use the least ranked entry state on the walk as its starting state.
// Once all demands are met, a single angle and closing transfer can be
// priced exactly, or the walk can continue on additional blank angles.
struct Sweep {
 const Graph&a;
 const Need&f;const Need&back;
 const Group&G;
 int n;vector<vector<E>> pred;vector<vector<A>> in;
 vector<vector<A>> C;
 vector<vector<E>> T;
 VI ord,ix;
 Cost calls=0,ca=0,tr=0,plans=0;
 struct Hit{ uint64_t key=0;Num value=0; };
 vector<Hit> cache,post;
 int start;vector<Num> finish;vector<pair<int,Num>> closecost;
 Sweep(const Graph&g,const Need&v,const Need&B):a(g),f(v),back(B),G(a.G),n(a.s),pred(n),in(n),C(n),T(n),ix(n),cache(1<<19),post(1<<19),finish(n,a.limit),closecost(n*48,{-1,0}){
   vector<Num> last(n,a.limit);
   for(int i=0;i<a.n;i++)if(!a.mask[i])for(auto c:a.C[i])last[c.y]=min(last[c.y],c.w);
   for(auto e:a.T)if(Cost(last[e.x])+e.w<finish[e.y])finish[e.y]=last[e.x]+e.w;
   for(auto&vs:a.C)for(auto c:vs){C[c.x].push_back(c);in[c.y].push_back(c);}
   for(auto t:a.T){T[t.x].push_back(t);pred[t.y].push_back(t);}
   auto cost=[](auto u,auto v){return u.w<v.w;};
   for(auto&v:C)std::sort(v.begin(),v.end(),cost);
   for(auto&v:T)std::sort(v.begin(),v.end(),cost);
   for(int i=0;i<n;i++)if(C[i].size())ord.push_back(i);
   auto rank=[&](int r){int i=a.w.type[r];return std::tuple(-a.k[i]-a.h[i],-a.k[i],int(C[r].size()),r);};
   std::sort(ord.begin(),ord.end(),[&](int i,int j){return rank(i)<rank(j);});
   for(int j=0;j<int(ord.size());j++)ix[ord[j]]=j;
 }
 // Cache keys distinguish the starting state, native state, frame,
 // remaining mask and blank count. A collision of slots alone never prunes.
 void search(int r,int F,int R,int b,Cost room){
   ++calls;
   uint64_t key=(((uint64_t(start)+1)*n+r)*48+F)*384+64*b+R;
   Hit& c=cache[(key*11995408973635179863ULL)>>(64-19)];
   if(c.key==key&&c.value>=room)return;
   c.key=key;c.value=Num(room);
   auto&V=f.V[64*b+R];
   Cost close=back.V[64*b+G.mask[F][R]][start];
   if(!R&&!b){
    auto [key,cost]=closecost[r*48+F];
    if(key==start&&cost<room)throw std::runtime_error("single-apex face below bound");
    close=finish[start];
   }
   for(auto h:C[r]) {
    ca++;
    if(h.w+close>=room)break;
    Cost left=room-h.w;
    if(V[h.y]>=left)continue;

    uint64_t pkey=(((uint64_t(start)+1)*n+h.y)*48+F)*384+64*b+R;
    Hit& z=post[(pkey*11995408973635179863ULL)>>(64-19)];
    if(z.key==pkey&&z.value>=left)continue;
    z.key=pkey;z.value=Num(left);
    plans++;
    for(auto e:T[h.y]){
      tr++;
      if(e.w+close>=left)break;
      int frame=G.product[F][e.g];

      if(ix[e.y]<ix[start])continue;
      int S=G.mask[G.inverse[e.g]][R];
      if((S&a.mask[e.j])!=a.mask[e.j])continue;
      int q=S^a.mask[e.j],t=max(0,b-a.h[e.j]);
      if(Cost(e.w)+f.U[64*t+q][e.y]>=left)continue;
      search(e.y,frame,q,t,left-e.w);
    }
   }
 }
 void run(){
   int q=0;
   for(int r:ord) {
    int i=a.w.type[r];
    if(!a.k[i]&&!a.h[i])break;
    start=r;
    // The product of the incoming frame and t.g must be the identity.
    for(auto t:pred[r])for(auto h:in[t.x]){
     auto&v=closecost[h.x*48+G.inverse[t.g]];
     Cost c=Cost(t.w)+h.w;
     if(c<a.limit&&(v.first!=r||c<v.second))v={r,Num(c)};
    }
    int R=63^a.mask[i],b=5-a.h[i];
    if(f.U[64*b+R][r]<a.limit)search(r,0,R,b,a.limit);
    if(++q%20000==0) cout<<"r "<<q<<" k "<<a.k[i]<<" calls "<<calls<<" ca "<<ca<<" tr "<<tr<<" plans "<<plans<<" time "<<elapsed()<<endl;

   }
   cout<<"end "<<q<<" calls "<<calls<<" ca "<<ca<<" tr "<<tr<<" plans "<<plans<<" time "<<elapsed()<<endl;
 }
};
}

int main(int argc,char** argv) {
    using namespace long_physical;
    try {
        elapsed();
        check(argc==3,"usage: long catalog charges");
        Model m(argv[1],argv[2]);
        Walks w(m);
        Graph d(w);
        d.empty();
        Need forward(d,false),backward(d,true);
        for(Need* p:{&forward,&backward}) {
            p->build();
            p->build(true);
        }
        Sweep(d,forward,backward).run();
        cout<<"Verified both physical classes for n >= 11."<<endl;
        return 0;
    } catch(const std::exception& error) {
        std::cerr<<"verification failed: "<<error.what()<<std::endl;
        return 1;
    }
}
