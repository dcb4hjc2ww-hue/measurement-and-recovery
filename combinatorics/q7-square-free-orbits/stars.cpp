// Complete one- and two-star re-optimizations for the supplied 251 seeds.
// A change at a star may simultaneously reassign every edge incident there.
#define main orbit_driver
#include "orbits.cpp"
#undef main
#include <deque>
#include <tuple>
using ll=long long;
int wt(int x){return __builtin_popcount(x);}
using Options=vector<int>;
struct Local {
    array<int,128> bad{}; // directions participating in an uncovered conflict
    array<int,7> conflict{};
    int max=0;
    void init(const Graph& g,int x){
        for(int i=1;i<128;i*=2) for(int j=1;j<i;j*=2){
            if((g[x^i]&j)&&(g[x^j]&i)){
                conflict[__builtin_ctz(i)]|=j;
                conflict[__builtin_ctz(j)]|=i;
            }
        }
        for(int t=1;t<128;t++){
            int i=t&-t,z=t^i,w=z&conflict[__builtin_ctz(i)];
            bad[t]=bad[z]|(w? w|i:0);
            if(!bad[t])max=std::max(max,wt(t));
        }
        assert(bad[g[x]]==0 && max==wt(g[x]));
    }
    Options above(int k,int ignore)const{
        Options a;
        for(int t=0;t<128;t++) if(!(bad[t]&~ignore)&&wt(t)>=k)a.push_back(t);
        return a;
    }
};
void setstar(Graph& h,int x,int t){
    for(int i=1;i<128;i*=2)if((h[x]^t)&i)h[x^i]^=i;
    h[x]=t;
}
string encode(const Graph& h){
    string out; int acc=0,n=0;
    for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){
        acc=2*acc+!!(h[x]&d);if(++n==4){out.push_back("0123456789abcdef"[acc]); n=acc=0;}
    }
    return out;
}
ll countBy[8]{},tested[3]{},touch[3]{};
int peak=0;
map<Graph,int> known;
deque<Graph> todo;
// Sort the seven axes by an isometry invariant before minimizing over ties.
// For each axis count the 16 star-pair types by degree and edge presence,
// with an extra separation by the agreement of the endpoint directions.
pair<Graph,int> normalized(const Graph& h){
    array<array<int,96>,7> label{};
    for(int i=0;i<7;i++) for(int x=0;x<128;x++)if(!(x>>i&1)){
        int a=h[x],b=h[x^(1<<i)];
        int j=(wt(a)-4)+(wt(b)-4)+3*((a>>i)&1)+6*wt(a&b);
        assert(j>=0 && j<96);
        label[i][j]++;
    }
    array<int,7> idx={0,1,2,3,4,5,6};
    sort(idx.begin(),idx.end(),[&](int a,int b){return label[a]<label[b];});
    Graph best;best.fill(255);int stab=0;
    auto loop=[&](auto& rec,int i)->void{
        if(i==7){
            Graph p{},z{};
            for(int d=0;d<7;d++) for(int x=0;x<(1<<d);x++)
                p[x^(1<<d)]=p[x]|(1<<idx[d]);
            Graph inv{};for(int x=0;x<128;x++)inv[p[x]]=x;
            for(int x=0;x<128;x++) z[x]=inv[h[p[x]]];
            for(int t=0;t<128;t++){
                int k=0;while(k<128&&best[k]==z[k^t]) k++;
                if(k==128){stab++;continue;}
                if(best[k]<z[k^t]) continue;
                for(;k<128;k++)best[k]=z[k^t];
                stab=1;
            }
            return;
        }
        for(int j=i;j<7 && label[idx[j]]==label[idx[i]];j++){
            swap(idx[i],idx[j]);rec(rec,i+1);swap(idx[i],idx[j]);
        }
    };loop(loop,0);
    assert(stab>0&&645120%stab==0);return {best,stab};
}
ofstream* out;
void save(const Graph& h,int type,int enc){
    countBy[type]++;
    validate(h);
    for(auto d:h) if(wt(d)<4||wt(d)>5){
        cout<<"EXCEPTION "<<encode(h)<<endl;
        exit(2);
    }
    auto [a,s]=normalized(h);
    if(!known.count(a)){
        known[a]=s;
        todo.push_back(a);
        *out<<enc<<","<<type<<","<<encode(a)<<","<<s<<"\n";
    }
}
void analyze(const Graph& g,int enc){
    array<Local,128>C{};
    array<Options,128>base;
    for(int x=0;x<128;x++){
        C[x].init(g,x);base[x]=C[x].above(C[x].max,0);
        peak=max(peak,(int)base[x].size()); tested[0]++;
        for(int t:base[x])if(t!=g[x]){auto h=g;setstar(h,x,t);save(h,0,enc);}
    }
    for(int x=0;x<128;x++)for(int y=x+1;y<128;y++){
        int z=x^y,d=wt(z);
        if(d>2)continue;
        tested[d]++;
        bool changed=false;
        if(d==2){
            // Removing one conflict pair increases local capacity by at most 1.
            auto A=C[x].above(C[x].max-1,z),B=C[y].above(C[y].max-1,z);
            for(int a:A)for(int b:B){
                if(a==g[x]||b==g[y]||(a&b&z)==z||wt(a)+wt(b)<C[x].max+C[y].max)continue;
                assert(wt(a)+wt(b)==C[x].max+C[y].max);
                auto h=g;setstar(h,x,a);setstar(h,y,b);save(h,2,enc);changed=true;
            }
        }else{
            // Without common edge, the optimizations off that edge decouple.
            // With it, opposite parallel edge present => not both side edges.
            auto A=C[x].above(C[x].max-2,0),B=C[y].above(C[y].max-2,0);
            int opp=0;
            for(int i=1;i<128;i*=2)if(i!=z&&(g[x^i]&z))opp|=i;
            for(int a:A)for(int b:B){
                if((a|b)&z)continue;
                for(int c:{0,z}){
                    if(c&&(a&b&opp))continue;
                    if(wt(a)+wt(b)+!!c<C[x].max+C[y].max-!!(g[x]&z))continue;
                    if((a|c)==g[x]||(b|c)==g[y])continue;
                    if(!((a^g[x])&~z)||!((b^g[y])&~z))continue;
                    auto h=g;setstar(h,x,a|c);setstar(h,y,b|c);save(h,1,enc);changed=true;
                }
            }
        }
        if(changed)touch[d]++;
    }
}
#ifndef INCLUDED_STARS
int main(){
    array<int,7> pi={0,1,2,3,4,5,6};
    do{
        Graph p{};
        for(int j=0;j<128;j++)for(int d=0;d<7;d++)p[j]|=((j>>d)&1)<<pi[d];
        perms.push_back(p);
    }while(next_permutation(pi.begin(),pi.end()));
    ifstream pub("reference/reps.csv"),fam("graphs.csv"),rep("orbits.csv");string line;
    map<string,Graph> base;
    getline(pub,line);
    while(getline(pub,line)){
        auto f=fields(line); Graph g{};decode(g,f[1],7,0,true);validate(g);
        auto [h,s]=normalized(g);known[h]=s;
    }
    getline(fam,line);
    while(getline(fam,line)){
        auto f=fields(line);Graph g{};decode(g,f[3],6,0,false);decode(g,f[4],6,64,false);
        for(int u=0;u<64;u++) if(0xe7e718e7e718e7e7ull>>u&1) advance(g,u,6);
        base[f[0]+f[1]+f[2]]=g;
    }
    getline(rep,line);
    while(getline(rep,line)){
        auto f=fields(line);Graph g=base.at(f[0]+f[1]+f[2]);validate(g);
        auto [h,s]=normalized(g);known[h]=s;
    }
    assert(known.size()==251);
    ofstream data("neighbors.csv");out=&data;data<<"parent,type,canonical,stabilizer\n";
    for(auto& [g,s]:known){todo.push_back(g);data<<"-1,-1,"<<encode(g)<<","<<s<<"\n";}
    int enc=0;
    while(!todo.empty() && known.size()<30000){
        auto g=todo.front();todo.pop_front();analyze(g,enc++);
        if(enc==251||enc%500==0){data.flush();cerr<<"processed "<<enc<<" reached "<<known.size()<<endl;}
    }
    ll total=0;
    for(auto& [g,s]:known)total+=645120/s;
    cout<<"Reached "<<known.size()<<" classes, "<<total<<" labelled. Pending "<<todo.size()<<"\n";
    for(int i=0;i<3;i++)cout<<i<<" tested "<<tested[i]<<" changed "<<countBy[i]<<" pairs "<<touch[i]<<"\n";
    cout<<"peak star multiplicity "<<peak<<", total classes "<<known.size()<<endl;
}
#endif
