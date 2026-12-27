#define SIX_HELPERS
#include "Six.cpp"
// All gluings of two six-cubes with at least 131 edges, smaller-direction cases.
struct Face6{
    V d[6]{};
    int count[6]{};
    G<6> g{};
    Face6(const G<6>& a):g(a){
        for(int i=0;i<6;i++){
            for(int x=0;x<64;x++)if(a[x]>>i&1)d[i]|=1ull<<x;
            count[i]=pop(d[i])/2;
        }
    }
};
int first(V x){return __builtin_ctzll(x);}
V low6[6];
V flip(V m,int i){return ((m&low6[i])<<(1<<i))|((m&~low6[i])>>(1<<i));}
string repr(const G<7>& h){
    string out; int acc=0,n=0;
    for(int d=1;d<128;d*=2)for(int x=0;x<128;x++)if(!(x&d)){
        acc=2*acc+!!(h[x]&d);if(++n==4){out.push_back("0123456789abcdef"[acc]); n=acc=0;}
    }
    return out;
}
map<G<7>,int> seven;
struct Join7{
    V adj[64],seen;int mate[64];int target;G<6> a,b;
    void emit(V keep){
        assert(pop(keep)==target);
        G<7> g;
        for(int i=0;i<64;i++){
            g[i]=a[i]|((keep>>i&1)<<6);
            g[64+i]=b[i]|((keep>>i&1)<<6);
        }
        auto [h,s]=canon<7>(g);assert(s>0&&645120%s==0);
        if(seven.emplace(h,s).second){
            for(int y:h)if(pc(y)<4||pc(y)>5){
                cerr<<"DEGREE EXCEPTION "<<repr(h)<<endl;break;
            }
        }
        raw++;
    }
    void choose(V kept,V blocked,V todo){
        while(todo){
            int x=first(todo);todo&=todo-1;
            if((blocked>>x)&1)return;
            if((kept>>x)&1)continue;
            V w=adj[x]&~blocked;
            if(kept&w)return;
            kept|=1ull<<x;blocked|=w;
            while(w){
                int i=mate[first(w)];if(i<0)return;
                todo|=1ull<<i;w&=w-1;
            }
        }
        if(~(kept|blocked)==0){emit(kept);return;}
        int x=first(~(kept|blocked));assert(mate[x]>=0);
        choose(kept,blocked,1ull<<x);
        choose(kept,blocked,1ull<<mate[x]);
    }
    bool extend(int x){
        for(V s=adj[x]&~seen;s;s&=s-1){
            int y=first(s);if(seen>>y&1)continue;seen|=1ull<<y;
            if(mate[y]<0||extend(mate[y])){mate[y]=x;return true;}
        }
        return false;
    }
    void full(const Face6& h,const Face6& g,int r,const V* common){
        passed++;
        for(int x=0;x<64;x++){
            V z=0;
            for(int i=0;i<6;i++)if(common[i]>>x&1)z|=1ull<<(x^(1<<i));
            adj[x]=z;
        }
        fill_n(mate,64,-1);int size=0;
        for(int x=0;x<64;x++)if(!(pc(x)&1)){
            seen=0;if(extend(x)&&++size>64-target)return;
        }
        assert(size==64-target);leaves++;
        V freebits=~0ull;
        for(int x=0;x<64;x++)if((pc(x)&1)&&mate[x]>=0){
            mate[mate[x]]=x;freebits^=(1ull<<x)|(1ull<<mate[x]);
        }
        for(int x=0;x<64;x++){a[x]=h.g[x];b[x]=g.g[x^r];}
        choose(0,0,freebits);
    }
    inline void solve(const Face6& h,const Face6& g,int r){
        V freebits=~0ull,c[6];
        for(int i=0;i<6;i++){
            V z=c[i]=h.d[i]&g.d[i];
            V e=z&freebits&(freebits>>(1<<i))&low6[i];
            freebits^=e|(e<<(1<<i));
        }
        if(pop(freebits)<2*target-64)return;
        freebits=~0ull;
        for(int i=5;i>=0;i--){
            V e=c[i]&freebits&(freebits>>(1<<i))&low6[i];
            freebits^=e|(e<<(1<<i));
        }
        if(pop(freebits)<2*target-64)return;
        full(h,g,r,c);
    }
} joiner;
vector<Face6> read6(int n){
    vector<Face6> v;ifstream f("private/q6-"+to_string(n)+".bin",ios::binary);assert(f.good());
    G<6> g;while(f.read((char*)g.data(),64))v.emplace_back(g);return v;
}
#ifndef SEVEN_HELPERS
int main(int argc,char**argv){
    assert(argc>=2);int t=stoi(argv[1]);assert(t==40||t==41);
    for(int i=0;i<6;i++)low6[i]=~0ull/((1ull<<(1<<i))+1);
    joiner.target=t;
    Isom<6> group;auto a=read6(132),b=read6(172-t);
    int start=argc>=3?stoi(argv[2]):0;
    int end=argc>=4?min(stoi(argv[3]),int(b.size())):int(b.size());
    for(int k=start;k<end;k++){
        if(k%100==0)cerr<<k<<" / "<<end<<" tested "<<tried<<" matching "<<passed<<" feasible "<<leaves<<" graphs "<<raw<<" orbits "<<seven.size()<<endl;
        for(int j=0;j<720;j++){
            auto& p=group.p[j];auto& inv=group.inv[j];G<6> bp;
            const Face6* fit[128];int n=0;
            for(int i=0;i<(int)a.size()&&(t!=40||i<=k);i++){
                bool ok=true;
                for(int d=0;d<6;d++)if(a[i].count[d]+b[k].count[lo(p[1<<d])]<t){ok=false;break;}
                if(ok)fit[n++]=&a[i];
            }
            if(!n)continue;
            for(int x=0;x<64;x++)bp[x]=inv[b[k].g[p[x]]];
            Face6 face(bp);tried+=64*n;
            for(int z=0;z<64;z++){
                if(z)for(auto& m:face.d)m=flip(m,lo(z));
                for(int i=0;i<n;i++)joiner.solve(*fit[i],face,z^(z>>1));
            }
        }
    }
    cerr<<"final "<<end<<" tested "<<tried<<" matching "<<passed<<" feasible "<<leaves<<" graphs "<<raw<<" orbits "<<seven.size()<<endl;
    ofstream f(argc>=5?argv[4]:"min"+to_string(t)+".csv");f<<"parent,type,canonical,stabilizer\n";long long total=0;
    for(auto&[g,s]:seven){f<<-1<<","<<t<<","<<repr(g)<<","<<s<<"\n";total+=645120/s;}
    cout<<seven.size()<<" classes representing "<<total<<" labelled graphs"<<endl;
}
#endif
