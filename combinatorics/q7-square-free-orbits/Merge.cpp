#define main first_main
#include "orbits.cpp"
#undef main
int main(int argc,char **argv){
    assert(argc>2);
    Graph pi{};iota(pi.begin(),pi.begin()+7,0);
    do{
        Graph p{};
        for(int x=1;x<128;x++)p[x]=p[x&(x-1)]|(1<<pi[__builtin_ctz(x)]);
        perms.push_back(p);
    }while(next_permutation(pi.begin(),pi.begin()+7));
    assert(perms.size()==5040);
    map<Graph,int> known;
    map<int,long long> total;
    map<int,int> axis,zero;
    ofstream out(argv[1]);out<<"parent,type,canonical,stabilizer\n";
    for(int i=2;i<argc;i++){
        ifstream f(argv[i]);assert(f.good());
        string line;getline(f,line);int collisions=0;set<Graph> batch;
        while(getline(f,line)){
            auto r=fields(line);assert(r.size()==4&&r[2].size()==112);Graph g{};
            decode(g,r[2],7,0,true);validate(g);auto [a,s]=canonical(g);
            assert(s==stoi(r[3])&&batch.insert(a).second);
            int m=64,h=0;
            for(int d=1;d<128;d*=2){
                int k=0;for(int x:g)k+=!!(x&d);
                m=min(m,k/2);
            }
            for(int x=0;x<64;x++)h+=g[x]==g[127-x];
            if(stoi(r[1])>=40&&stoi(r[1])<44)assert(m==stoi(r[1]));
            if(!known.emplace(a,s).second){collisions++;continue;}
            total[m]+=645120/s;axis[m]++;zero[m]+=!h;out<<line<<"\n";
        }
        cout<<argv[i]<<" classes "<<batch.size()<<" repeated "<<collisions<<" new "<<batch.size()-collisions<<endl;
    }
    long long all=0;int zeros=0;
    for(auto [k,num]:axis){
        cout<<"least direction "<<k<<" classes "<<num<<" labelled "<<total[k]<<" no matches "<<zero[k]<<endl;
        all+=total[k];zeros+=zero[k];
    }
    cout<<"total "<<known.size()<<" labelled "<<all<<" zero "<<zeros<<endl;
}
