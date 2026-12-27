// All replacements of two coordinate classes, then test matching slack on triples.
// No orbits are inferred from the search. Verify any new codes with verify.cpp.
#define INCLUDED_STARS
#include "stars.cpp"
using U=uint64_t;
int lo(U x){return __builtin_ctzll(x);}
int pc(U x){return __builtin_popcountll(x);}
struct Axis{
    int d,idx[64],inv[128],partner[64];
    U adj[64]{},seen,actual=0,free=~0ull;
    vector<U> answers;
    bool augment(int u){
        for(U B=adj[u];B;B&=B-1){
            int v=lo(B);if(seen>>v&1)continue;seen|=1ull<<v;
            if(partner[v]<0||augment(partner[v])){
                partner[u]=v;partner[v]=u;return true;
            }
        }
        return false;
    }
    int init(const Graph& g,int i,int mask){
        d=i;int cnt=0;
        for(int x=0;x<128;x++)if(!(x&i)){idx[cnt]=x;inv[x]=cnt++;}
        for(int u=0;u<64;u++){
            int x=idx[u];
            if(g[x]&i)actual|=1ull<<u;
            for(int m=g[x]&g[x^d]&~mask;m;m&=m-1)adj[u]|=1ull<<inv[x^(m&-m)];
        }
        fill(partner,partner+64,-1); int r=0;
        for(int u=0;u<64;u++)if(pc(idx[u])%2==0){seen=0;if(augment(u))r++;}
        for(int u=0;u<64;u++)if(partner[u]>=0)free^=1ull<<u;
        return 64-r-pc(actual);
    }
    void go(U yes,U no,U wait){
        while(wait){
            int v=lo(wait);wait&=wait-1;
            if((no>>v)&1)return;
            if((yes>>v)&1)continue;
            U block=adj[v]&~no;if(yes&block)return;
            yes|=1ull<<v;no|=block;
            while(block){
                int p=partner[lo(block)];if(p<0)return;
                wait|=1ull<<p;block&=block-1;
            }
        }
        if(~(yes|no)==0){
            assert(pc(yes)==pc(actual));answers.push_back(yes);return;
        }
        int i=lo(~(yes|no));assert(partner[i]>=0);
        go(yes,no,1ull<<i);go(yes,no,1ull<<partner[i]);
    }
    void apply(Graph& g,U old,U next)const{
        for(U u=old^next;u;u&=u-1){
            int x=idx[lo(u)];g[x]^=d;g[x^d]^=d;
        }
    }
};
long long hits=0,visits=0,flips=0;size_t bound=0;map<long long,long long> classes;
void dfs(vector<Axis>& X, int k,Graph& g,int changed,int enc,int mask){
    if(k==(int)X.size()){hits++;if(changed){flips++;save(g,(int)X.size(),enc);}return;}
    auto& a=X[k];
    for(auto y:a.answers){
        visits++;
        a.apply(g,a.actual,y);
        bool ok=true;
        for(U u=y&~a.actual;u&&ok;u&=u-1){
            int x=a.idx[lo(u)];
            for(int m=g[x]&g[x^a.d]&mask&~a.d;m;m&=m-1)
                if(g[x^(m&-m)]&a.d){ok=false;break;}
        }
        // A prior changed edge can also close a square along an unchanged edge.
        // Check both axes once, by all perpendicular pairs with the earlier directions.
        int before=0;for(int i=0;i<k;i++)before|=X[i].d;
        for(U u=y;u&&ok;u&=u-1){
            int x=a.idx[lo(u)];
            for(int m=g[x]&g[x^a.d]&before;m;m&=m-1)
                if(g[x^(m&-m)]&a.d){ok=false;break;}
        }
        if(ok)dfs(X,k+1,g,changed+(y!=a.actual),enc,mask);
        a.apply(g,y,a.actual);
    }
}
#ifndef INCLUDED_PLANES
int main(int argc,char **argv){
    assert(argc>=4);int n=stoi(argv[2]),limit=stoi(argv[3]);
    ifstream f(argv[1]);string line;assert(f.good());getline(f,line);
    ofstream data("extra"+to_string(n)+".csv");out=&data;data<<"parent,type,canonical,stabilizer\n";
    vector<Graph> all;
    while(getline(f,line)){
        auto r=fields(line);Graph g{};decode(g,r[2],7,0,true);validate(g);
        auto [a,s]=normalized(g);known[a]=s;all.push_back(g);
    }
    map<int,int> slack;
    for(int enc=0;enc<(int)all.size();enc++){
        auto g=all[enc];
        for(int m=1;m<128;m++)if(pc(m)==n){
            vector<Axis>X(n);int q=0,loss=0;
            for(int t=m;t;t&=t-1)loss+=X[q++].init(g,t&-t,m);
            slack[loss]++;
            if(loss||!limit)continue;
            for(auto& a:X){a.go(0,0,a.free);bound=max(bound,a.answers.size());}
            sort(X.begin(),X.end(),[](auto& a,auto& b){return a.answers.size()<b.answers.size();});
            int before=hits;
            dfs(X,0,g,0,enc,0);
            assert(hits>before);classes[hits-before]++;
            if(known.size()>=all.size()+limit){cout<<"Safety cap\n";return 1;}
        }
    }
    for(auto [a,b]:slack)cout<<"Slack "<<a<<" at "<<b<<" groups\n";
    for(auto [a,b]:classes)cout<<"Ways "<<a<<" at "<<b<<" groups\n";
    cout<<"Fanout "<<bound<<" visits "<<visits<<" solutions "<<hits<<" changed "<<flips<<" new "<<todo.size()<<endl;
}
#endif
