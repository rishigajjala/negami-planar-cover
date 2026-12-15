// Compare the complete Many pipeline, including segment screening and
// the balance comparisons, with literal intervals on small test rings.
#include "../proof/search.hpp"
#include <random>
#include <streambuf>

using namespace cover;
struct Quiet:std::streambuf{
    int overflow(int c) override {return c;}
};

struct Analysis {
    Cost returns=0,balanced=0;
    bool violation=false;
};
struct Choice {
    int phase,frame;
};
struct Ring {
    Model& m;
    Walks& w;
    const vector<Disk> catalog;
    std::mt19937 rng{20261215};
    vector<int> short_triple,long_triple,other;
    int k,laps;
    vector<vector<pair<int,Cost>>> edges;
    vector<Choice> history;
    Ring(Model& mm,Walks& ww):m(mm),w(ww),catalog(m.disk){
        for(int i=0;i<int(catalog.size());++i){
            auto& d=catalog[i];
            if(d.side[0].marks.size()==3){
                if(d.bank())long_triple.push_back(i);
                else short_triple.push_back(i);
            }
            if(!d.bank())other.push_back(i);
        }
        check(!long_triple.empty() && !short_triple.empty(),"missing test sectors");
    }
    int choose(const vector<int>& set){ return set[rng()%set.size()]; }

    // A lower bound per angle permits only one or two complete turns.
    // The vertices have genuine catalog messages. Incidences, prices
    // and joins are synthetic to exercise both failure and success.
    void build(int trial) {
        int family=trial%5;
        laps=trial%7==0?2:1;
        k=family==0?4:int(4+rng()%5);
        w.pre=k; w.vertices=2*k; w.type.resize(2*k);
        w.potential.assign(2*k,0);w.edges.clear();
        m.angles=k; m.types=k; m.disk.clear(); m.link.clear();
        m.base.resize(k);m.extra.resize(k);
        for(auto& v:m.values)v.resize(k);
        vector<int> p(k),z(k);
        int bank_count=(family==0?1:int(rng()%3));
        Cost unit=w.cap/((laps+1)*k)+1;
        for(int i=0;i<k;++i) {
            int original=i<bank_count?choose(long_triple):
                (family==4 && rng()%2?choose(other):choose(short_triple));
            m.disk.push_back(catalog[original]);
            auto& d=m.disk.back();
            w.type[i]=w.type[k+i]=i;
            z[i]=d.bank()?(family==0?3:int(rng()%6)):0;
            p[i]=int(rng()%48);
            if(family<=2 && d.side[0].marks.size()==3){
                // The first family gives the two runs AAA and BBB after
                // extending one positive bank by another triple.
                int sign=family==0?(i?1:0):int(rng()%2);
                vector<int> options;
                for(int g=0;g<48;++g){
                    bool ok=true;
                    for(int t:d.side[0].marks)if(m.group.p[g][t]%2!=sign)ok=false;
                    if(ok)options.push_back(g);
                }
                p[i]=choose(options);
            }
            auto price=[&](){return Price(unit+(family==0?0:Cost(rng()%unit)));};
            m.base[i]=price();
            m.extra[i]=d.bank()?i:-1;
            Cost low=m.base[i];
            for(auto& v:m.values){
                v[i]=price();
                if(d.bank())low=min(low,Cost(v[i]));
            }
            w.edges.push_back({i,k+i,i,low});
        }
        edges.assign(k,{});
        for(int i=0;i<k;++i){
            int j=(i+1)%k;
            int after=m.group.product[p[i]][m.disk[i].message(z[i]).exit];
            int g=m.group.product[m.group.inverse[after]][p[j]];
            auto add=[&](int h,Cost cost){
                edges[i].emplace_back(h,cost);
                int t=int(m.link.size());
                m.link.push_back({i,j,h});
                w.edges.push_back({k+i,j,-1-t,cost});
            };
            add(g,family==0?0:Cost(rng()%(unit/3)));
            if(i<2 && rng()%2)add(rng()%2?g:int(rng()%48),rng()%(unit/4));
        }
    }

    // Use a circular list of actual labels. Count pairs of disjoint
    // intervals whose designated final interval ends on the last sector.
    // The first physical corner follows the cut at that sector's end.
    void inspect(Analysis& r,int start){
        vector<int> letters;
        vector<array<bool,6>> extra;
        int begin=0;
        for(int i=0;i<int(history.size());++i){
            auto [z,p]=history[i];
            int j=(start+i)%k;
            if(i+1==int(history.size()))begin=int(letters.size());
            for(int x:m.disk[j].message(z).word)
                if(x>=6)letters.push_back(m.group.p[p][x-6]);
            if(z>=3) {
                array<bool,6> triple{};
                for(int t=0;t<3;++t){
                    int x=letters[letters.size()-3];
                    letters.push_back(x);triple[x]=true;
                }
                extra.push_back(triple);
            }
        }
        int n=int(letters.size());
        if(n<12)return;
        vector<int> ends;
        for(int e=0;e<n;++e){
            bool distinct=true;
            array<int,6> count{};
            for(int t=0;t<6;++t)if(count[letters[(e+n-t)%n]]++)distinct=false;
            if(distinct)ends.push_back(e);
        }
        Cost pairs=0;
        for(int e:ends)if(e>=begin)for(int f:ends){
            int d=std::abs(e-f);
            if(d>=6 && n-d>=6)++pairs;
        }
        if(!pairs)return;
        r.returns+=pairs;
        array<int,6> count{};
        array<int,3> axis{};
        for(int x:letters){++count[x];++axis[x/2];}
        if(axis[0]!=axis[1]||axis[1]!=axis[2])return;
        r.balanced+=pairs;
        for(int i=0;i<6;++i)for(int j=0;j<6;++j)if(count[i]<count[j]){
            bool gain=false;
            for(auto& t:extra)if(t[i]&&!t[j])gain=true;
            if(!gain)return;
        }
        r.violation=true;
    }

    void enumerate(Analysis& result,int start,int frame,Cost cost){
        if(cost>=w.cap)return;
        if(!history.empty() && int(history.size())%k==0){
            if(!frame)inspect(result,start);
            if(int(history.size())==laps*k)return;
        }
        int i=(start+int(history.size()))%k;
        auto& d=m.disk[i];
        for(int z=0;z<(d.bank()?6:1);++z){
            int q=m.group.product[frame][d.message(z).exit];
            history.push_back({z,frame});
            for(auto [g,c]:edges[i])
                enumerate(result,start,m.group.product[q][g],cost+c+m.pay(i,z));
            history.pop_back();
        }
    }

    void tests(int times){
        int hit=0,miss=0;Cost walks=0,balanced=0;
        Quiet quiet;
        for(int r=0;r<times;++r){
            build(r);
            Analysis truth;
            for(int s=0;s<k;++s)enumerate(truth,s,0,0);
            if(r%5==0)check(truth.violation,"positive test");
            auto* current=cout.rdbuf(&quiet);
            auto g=Masks(w,Many).network();
            Search run(w,g,true);
            bool failed=false;
            try{ run.run(); }
            catch(const std::runtime_error& e){
                if(std::string(e.what())!="multi-apex candidate passes both balance tests")throw;
                failed=true;
            }
            cout.rdbuf(current);
            check(failed==truth.violation,"wrong outcome on ring");
            if(failed)++hit;
            else{
                ++miss;
                if(truth.returns!=run.returns || truth.balanced!=run.balanced){
                    std::cerr<<"trial "<<r<<" expected "<<truth.returns<<" got "<<run.returns
                        <<" balanced "<<truth.balanced<<" got "<<run.balanced<<endl;
                    throw std::runtime_error("different candidate count on ring");
                }
                walks+=truth.returns;
                balanced+=truth.balanced;
            }
        }
        cout<<"matched "<<hit<<" failing and "<<miss<<" successful rings, "
            <<walks<<" identity returns on successful rings, "
            <<balanced<<" balanced on axes"<<endl;
    }
};
int main(int argc,char**argv){
    check(argc==3,"usage: many_rings catalog charges");
    Model m(argv[1],argv[2]);
    Walks w(m);
    Ring r(m,w);
    r.tests(2000);
}
