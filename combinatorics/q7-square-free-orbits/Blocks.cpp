#define INCLUDED_STARS
#include "stars.cpp"
#include <cstring>
// A Q7 is a cube of small cubes. Freeze all the edges of the small cubes.
// Each outer edge is a matching between corresponding small cubes.
// Choose its endpoints independently in their intersection graph, then
// enforce each outer square by forbidding a fourfold intersection.
using Quad=array<int,4>;
int firstbit(int x){return __builtin_ctz((unsigned)x);}
struct Optimum{uint16_t chosen;uint8_t size;};
struct Block{
    int adj[16],x,d;
    Optimum table[65536];
    Optimum best(int m){
        if(!m)return {0,0};
        auto& z=table[m];if(z.size)return z;
        int u=m&-m,nb=adj[firstbit(u)]&m;
        Optimum a=best(m^u^nb);a.chosen|=u;a.size++;
        if(!nb)return z=a;
        Optimum b=best(m^u);return z=(a.size>=b.size?a:b);
    }
};
struct State{int avail,yes,rep,score;};
int deposit(int n,int m){
    int x=0;
    for(;m;m&=m-1,n/=2)if(n&1)x|=m&-m;
    return x;
}
ll calls=0,solutions=0,changes=0,skips=0;
struct Engine{
    int freeaxes,ns,nb,index,used,how,cap;
    Graph orig;
    Block B[112];
    State S[112];
    vector<Quad>squares;
    int set(int i,int avail,int yes){
        Optimum e=B[i].best(avail);
        int a=wt(yes)+e.size,loss=S[i].score-a;
        S[i]={avail,yes,yes|e.chosen,a};return loss;
    }
    int setup(const Graph& g,int m,int id){
        int n=wt(m);freeaxes=m;orig=g;index=id;how=n;ns=128>>n;nb=0;
        squares.clear();int slot[128][7]{};int loss=0;
        for(int x=0;x<128;x++)if(!(x&~m))
        for(int t=m&~x;t;t&=t-1){
            int d=t&-t;slot[x][firstbit(d)]=nb;
            Block& b=B[nb];b.x=x;b.d=d;
            memset(b.table,0,sizeof(Optimum)*(1<<ns));
            for(int j=0;j<ns;j++){
                int v=x|deposit(j,127^m);int e=g[v]&g[v^d]&~m;
                b.adj[j]=0;
                for(int u=e;u;u&=u-1){
                    int k=wt(((u&-u)-1)&~m);
                    b.adj[j]|=1<<(j^(1<<k));
                }
                if(g[v]&d)loss--;
            }
            S[nb]={};loss-=set(nb,(1<<ns)-1,0);nb++;
        }
        for(int x=0;x<128;x++)if(!(x&~m))
        for(int t=m&~x;t;t&=t-1)for(int r=t&(t-1);r;r&=r-1){
            int a=firstbit(t),b=firstbit(r);
            squares.push_back({slot[x][a],slot[x][b],slot[x|(1<<a)][b],slot[x|(1<<b)][a]});
        }
        assert(loss>=0);used=0;return loss;
    }
    void emit(){
        Graph h=orig;
        for(int i=0;i<nb;i++){
            int d=B[i].d;
            for(int j=0;j<ns;j++){
                int v=B[i].x|deposit(j,127^freeaxes);
                if(!!(h[v]&d)!=!!(S[i].rep&(1<<j))){h[v]^=d;h[v^d]^=d;}
            }
        }
        solutions++;
        if(h!=orig){save(h,how,index);changes++;}
    }
    int force(int i,int u){
        auto s=S[i];assert(s.avail&u);
        return set(i,s.avail&~(u|B[i].adj[firstbit(u)]),s.yes|u);
    }
    // Partition by the first omitted edge in a violated square.
    // When the local maxima fit, split any remaining ties by a chosen bit.
    void search(int slack){
        calls++;used++;
        if(cap&&used>cap)return;
        for(auto q:squares){
            int z=S[q[0]].rep&S[q[1]].rep&S[q[2]].rep&S[q[3]].rep;
            if(!z)continue;
            int u=z&-z,k=0;State old[4];
            for(int i:q){
                auto s=S[i];old[k++]=s;
                if(s.yes&u)continue;
                int l=set(i,s.avail^u,s.yes);
                if(l<=slack)search(slack-l);
                S[i]=s;
                int loss=force(i,u);assert(loss==0);
            }
            for(int j=0;j<4;j++)S[q[j]]=old[j];
            return;
        }
        assert(!slack);
        for(int i=0;i<nb;i++){
            State s=S[i];
            for(int t=s.rep&~s.yes;t;t&=t-1){
                int u=t&-t;
                int l=set(i,s.avail^u,s.yes);
                if(l==0){
                    search(0);S[i]=s;
                    int loss=force(i,u);assert(!loss);
                    search(0);S[i]=s;return;
                }
                S[i]=s;
            }
        }
        emit();
    }
} E;
int main(int argc,char**argv){
    assert(argc==8);
    ifstream f(argv[1]);string line;assert(f.good());getline(f,line);
    int n=stoi(argv[2]),limit=stoi(argv[3]),minslack=stoi(argv[5]),maxslack=stoi(argv[6]);
    E.cap=stoi(argv[7]);assert(n>=3&&n<=5);
    while(getline(f,line)){
        auto r=fields(line);Graph g{};decode(g,r[2],7,0,true);validate(g);
        auto [a,s]=normalized(g);assert(!known.count(a));known[a]=s;todo.push_back(a);
    }
    ofstream data(argv[4]);assert(data.good());out=&data;data<<"parent,type,canonical,stabilizer\n";
    int enc=0;map<int,ll>slacks,ways;int peakNodes=0;
    while(!todo.empty() && enc<limit){
        auto g=todo.front();todo.pop_front();
        for(int m=1;m<128;m++)if(wt(m)==n){
            int l=E.setup(g,m,enc);slacks[l]++;
            if(l<minslack||l>maxslack)continue;
            auto before=solutions;E.search(l);
            if(E.cap&&E.used>E.cap){skips++;continue;}
            assert(solutions>before);
            ways[solutions-before]++;peakNodes=max(peakNodes,E.used);
        }
        if(++enc%50==0||enc==1){data.flush();cerr<<"processed "<<enc<<" reached "<<known.size()<<" calls "<<calls<<" skipped "<<skips<<endl;}
    }
    ll total=0;for(auto& [g,s]:known)total+=645120/s;
    cout<<"Checked "<<enc<<" reached "<<known.size()<<" pending "<<todo.size()<<" labelled "<<total<<endl;
    for(auto [k,v]:slacks)cout<<"slack "<<k<<": "<<v<<"\n";
    for(auto [k,v]:ways)cout<<"ways "<<k<<": "<<v<<"\n";
    cout<<"calls "<<calls<<" peak "<<peakNodes<<" solutions "<<solutions<<" changed "<<changes<<" skipped "<<skips<<endl;
}
