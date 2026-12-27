// Split with 42 crossings, both halves of size 131.
// Exhaust every case with at least two empty squares inside the two halves.
#define SEVEN_HELPERS
#include "Seven.cpp"
int holes6(const Face6& A){
    int z=0;
    for(int x=0;x<64;x++)for(int i=1;i<64;i*=2)for(int j=1;j<i;j*=2)
        if(!(x&(i|j))&&!((A.g[x]|A.g[x^i^j])&(i|j)))z++;
    return z;
}
int main(int argc,char**argv){
    for(int i=0;i<6;i++)low6[i]=~0ull/((1ull<<(1<<i))+1);
    joiner.target=42;Isom<6> group;
    vector<Face6> sets[3];
    for(auto a:read6(131)){int h=holes6(a);assert(h>=0&&h<3);sets[h].push_back(a);}
    assert(sets[0].size()==9588 && sets[1].size()==2443 && sets[2].size()==83);
    const int lower=argc>1?stoi(argv[1]):1;
    for(int t=2;t>=lower;t--)for(int u=t;u>=2-t;u--){
        tried=passed=leaves=raw=0;
        for(int k=0;k<(int)sets[t].size();k++){
            if(k%100==0)cerr<<t<<"+"<<u<<" at "<<k<<" placements "<<tried<<" full "<<passed<<" hits "<<leaves<<endl;
            auto &b=sets[t][k];
            for(int j=0;j<720;j++){
                auto& p=group.p[j];auto& inv=group.inv[j];G<6> bp;
                const Face6* fit[12114];int n=0;
                const int len=t==u?k+1:sets[u].size();
                int need[6];for(int d=0;d<6;d++)need[d]=42-b.count[lo(p[1<<d])];
                for(int i=0;i<len;i++){
                    auto& a=sets[u][i];bool ok=true;
                    for(int d=0;d<6;d++)ok &= a.count[d]>=need[d];
                    if(ok)fit[n++]=&a;
                }
                if(!n)continue;
                for(int x=0;x<64;x++)bp[x]=inv[b.g[p[x]]];
                Face6 face(bp);tried+=64*n;
                for(int z=0;z<64;z++){
                    if(z)for(auto& m:face.d)m=flip(m,lo(z));
                    for(int i=0;i<n;i++)joiner.solve(*fit[i],face,z^(z>>1));
                }
            }
        }
        cout<<t<<"+"<<u<<" final placements "<<tried<<" full matching calls "<<passed<<" hits "<<leaves<<" graphs "<<raw<<" classes "<<seven.size()<<endl;
    }
    if(!seven.empty()){
        ofstream out("holes42.csv");out<<"parent,type,canonical,stabilizer\n";
        for(auto&[g,s]:seven)out<<-1<<","<<42<<","<<repr(g)<<","<<s<<"\n";
    }
}
