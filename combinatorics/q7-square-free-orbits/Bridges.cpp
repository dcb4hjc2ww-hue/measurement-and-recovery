#define main use_orbits_helpers
#include "orbits.cpp"
#undef main
// Classify the possible bridge sets and test uniqueness by first principles.
// Each mask uses the vertex index as a bit position. The last bit of Q7
// is deleted from the lower endpoint after moving the split to that coordinate.
using Mask=uint64_t;
using Perm6=array<int,64>;
vector<Perm6> images;
map<Mask,pair<Mask,int>> cache;
pair<Mask,int> orbit(Mask w){
    if(cache.count(w))return cache[w];
    Mask least=~0ull;set<Mask> equivalent;
    static const Mask low[]={0x5555555555555555,0x3333333333333333,0x0f0f0f0f0f0f0f0f,0x00ff00ff00ff00ff,0x0000ffff0000ffff,0x00000000ffffffff};
    for(auto& p:images){
        Mask h=0;
        for(Mask m=w;m;m&=m-1)h|=1ull<<p[__builtin_ctzll(m)];
        for(int t=0;t<64;t++){
            if(t){
                int i=__builtin_ctz(t),d=1<<i;
                h=((h&low[i])<<d)|((h&~low[i])>>d);
            }
            least=min(least,h);equivalent.insert(h);
        }
    }
    pair<Mask,int> result={least,(int)equivalent.size()};
    for(auto x:equivalent)cache[x]=result;
    return result;
}
// A privately occupied neighbour of b is a retained site a adjacent to b
// in the common graph and to no other still unassigned discarded site.
// With two such sites, b cannot occur in any maximum independent set.
bool forced(Mask w,Mask* adj){
    Mask left=~w;Mask available=w;
    while(left){
        bool progress=false;
        for(Mask r=left;r;r&=r-1){
            int b=__builtin_ctzll(r);int degree=0;Mask owners=0;
            for(Mask n=adj[b]&available;n;n&=n-1){
                int a=__builtin_ctzll(n);
                if((adj[a]&left)==(1ull<<b)){owners|=1ull<<a;degree++;}
            }
            if(degree>=2){
                left^=1ull<<b;progress=true;
                available&=~owners;
            }
        }
        if(!progress)return false;
    }
    return true;
}
// Definitive test by forcing each omitted vertex individually and
// computing the maximum independent set size of the unused part via matching.
int maximum(Mask domain,const Mask* adj){
    int matched[64];fill_n(matched,64,-1);Mask seen;int result=__builtin_popcountll(domain);
    auto extend=[&](auto&self,int x)->bool{
        for(Mask m=adj[x]&domain;m;m&=m-1){
            int y=__builtin_ctzll(m);
            if(seen>>y&1)continue;
            seen|=1ull<<y;
            if(matched[y]<0||self(self,matched[y])){matched[y]=x;return true;}
        }
        return false;
    };
    for(Mask m=domain;m;m&=m-1){
        int i=__builtin_ctzll(m);
        if(__builtin_parity(i))continue;
        seen=0;result-=extend(extend,i);
    }
    return result;
}
int main(int argc,char**argv){
    assert(argc>=2);array<int,6> pi{};iota(pi.begin(),pi.end(),0);
    do{
        Perm6 p{};
        for(int i=1;i<64;i++)p[i]=p[i&(i-1)]|(1<<pi[__builtin_ctz(i)]);
        images.push_back(p);
    }while(next_permutation(pi.begin(),pi.end()));
    Mask fixed=orbit(0xe7e718e7e718e7e7ull).first;
    for(int z=1;z<argc;z++){
        ifstream f(argv[z]);assert(f.good());string line;getline(f,line);
        map<Mask,long long> incidence;map<Mask,set<int>> classes;
        int count=0,unique=0,quick=0,id=0;
        while(getline(f,line)){
            auto r=fields(line);Graph g{};decode(g,r[2],7,0,true);validate(g);
            int least=64;
            for(int d=1;d<128;d*=2){
                int n=0;for(auto x:g)n+=!!(x&d);
                least=min(least,n/2);
            }
            for(int d=1;d<128;d*=2){
                auto idx=[&](int x){return (x&(d-1))|((x&~(d-1))<<1);};
                Mask w=0,adj[64]{};
                for(int x=0;x<64;x++){
                    if(g[idx(x)]&d)w|=1ull<<x;
                    for(int i=1;i<64;i*=2)if(g[idx(x)]&g[idx(x)+d]&idx(i))adj[x]|=1ull<<(x^i);
                }
                if(__builtin_popcountll(w)!=least)continue;
                count++;quick+=forced(w,adj);
                assert(maximum(~0ull,adj)==least);
                int runner=0;
                for(Mask m=~w;m;m&=m-1){
                    int x=__builtin_ctzll(m);
                    runner=max(runner,1+maximum(~(adj[x]|(1ull<<x)),adj));
                }
                unique+=runner<least;
                auto [h,k]=orbit(w);incidence[h]+=645120/stoi(r[3]);classes[h].insert(id);
            }
            id++;
        }
        cout<<argv[z]<<" directions "<<count<<" unique "<<unique<<" two-leaf condition "<<quick<<" bridge shapes "<<incidence.size()<<endl;
        long long mass=0;
        for(auto [w,s]:incidence){
            int k=cache.at(w).second;assert(s%(7*k)==0);mass+=s;
            cout<<hex<<w<<dec<<" masks "<<k<<" graphs per mask "<<s/(7*k)<<" classes "<<classes[w].size();
            if(w==fixed){cout<<" prescribed";assert(s/(7*k)==3072&&classes[w].size()==72);}
            cout<<"\n";
        }
        cout<<"labelled graphs with last axis a minimum "<<mass/7<<endl;
    }
}
