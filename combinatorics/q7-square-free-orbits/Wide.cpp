#define SEVEN_HELPERS
#include "Seven.cpp"
#include <thread>
#include <mutex>
#include <atomic>
#include <chrono>
// Target 304. Test a least-used axis with t crossings, larger side u.
using Profile=array<int,6>;
struct Bank { V dir[6][64]; };
struct Plan { int j; vector<int> buckets; };
template<int d> inline V take(V avail,V common) {
    constexpr int s=1<<d;
    constexpr V mask=~V(0)/((1ull<<s)+1);
    V z=avail&(avail>>s)&common&mask;
    return avail^(z|(z<<s));
}
template<int d> inline V forward6(const Face6& a,const Bank& bank,int z,V m=~V(0)){
    if constexpr(d==6)return m;
    else return forward6<d+1>(a,bank,z,take<d>(m,a.d[d]&bank.dir[d][z]));
}
template<int d> inline V reverse6(const Face6& a,const Bank& bank,int z,V m=~V(0)){
    if constexpr(d<0)return m;
    else return reverse6<d-1>(a,bank,z,take<d>(m,a.d[d]&bank.dir[d][z]));
}
Profile prof(const Face6& a){Profile p;copy_n(a.count,6,p.begin());return p;}
int main(int argc,char**argv){
    assert(argc==7);
    int t=stoi(argv[1]),u=stoi(argv[2]),v=304-t-u;
    assert(u>=v&&u<=132&&v>=129&&t>=40&&t<=43);
    int from=stoi(argv[3]),to=stoi(argv[4]),nt=stoi(argv[5]);string file=argv[6];
    assert(nt>0&&nt<=16);
    for(int i=0;i<6;i++)low6[i]=~0ull/((1ull<<(1<<i))+1);
    joiner.target=t; const V threshold=2*t-64;
    Isom<6> group;auto a=read6(u),b=read6(v);to=min(to,int(b.size()));assert(0<=from&&from<to);
    map<Profile,vector<int>> by;
    for(int i=0;i<int(a.size());i++)by[prof(a[i])].push_back(i);
    vector<pair<Profile,vector<int>>> columns(by.begin(),by.end());
    map<Profile,vector<Plan>> schedule;
    vector<const vector<Plan>*> plan(to);
    for(int k=from;k<to;k++){
        Profile p=prof(b[k]);auto [it,fresh]=schedule.try_emplace(p);
        if(fresh)for(int j=0;j<720;j++){
            Plan x{j,{}};
            for(int i=0;i<int(columns.size());i++){
                bool ok=true;
                for(int d=0;d<6;d++)if(columns[i].first[d]+p[lo(group.p[j][1<<d])]<t){ok=false;break;}
                if(ok)x.buckets.push_back(i);
            }
            if(!x.buckets.empty())it->second.push_back(move(x));
        }
        plan[k]=&it->second;
    }
    long long goal=0;
    for(int k=from;k<to;k++)for(auto& p:*plan[k])for(int idx:p.buckets){
        auto& c=columns[idx].second;
        goal+=64ll*((u==v?upper_bound(c.begin(),c.end(),k):c.end())-c.begin());
    }
    cerr<<u<<"+"<<v<<" "<<from<<".."<<to<<" profiles "<<columns.size()<<"/"<<schedule.size()<<" placements "<<goal<<endl;
    auto start=chrono::steady_clock::now();mutex gate;atomic<int> next{from};int done=0;
    auto worker=[&](){
        while(true){
            int k=next++; if(k>=to)return;
            long long count=0;Bank bank;
            for(auto& job:*plan[k]){
                auto& p=group.p[job.j];auto& inv=group.inv[job.j];G<6> bp;
                for(int x=0;x<64;x++)bp[x]=inv[b[k].g[p[x]]];
                Face6 face(bp);
                for(int z=0;z<64;z++){
                    if(z)for(auto& m:face.d)m=flip(m,lo(z));
                    for(int d=0;d<6;d++)bank.dir[d][z]=face.d[d];
                }
                for(int idx:job.buckets)for(int i:columns[idx].second){
                    if(u==v&&i>k)break;
                    auto& h=a[i];count+=64;
                    V pass[64];
                    for(int z=0;z<64;z++)pass[z]=(V)pop(forward6<0>(h,bank,z))>=threshold;
                    for(int z=0;z<64;z++)if(pass[z]&&pop(reverse6<5>(h,bank,z))>=threshold){
                        V c[6];for(int d=0;d<6;d++)c[d]=h.d[d]&bank.dir[d][z];
                        lock_guard<mutex> lock(gate);joiner.full(h,face,z^(z>>1),c);
                    }
                }
            }
            lock_guard<mutex> lock(gate);tried+=count;done++;
            if(done%max(10,(to-from)/100)==0||done==to-from)
                cerr<<done<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" tested "<<tried<<" matching "<<passed<<" feasible "<<leaves<<" graphs "<<raw<<" orbits "<<seven.size()<<endl;
        }
    };
    vector<thread> threads;for(int i=0;i<nt;i++)threads.emplace_back(worker);for(auto&th:threads)th.join();
    assert(tried==goal);
    ofstream f(file);assert(f.good());f<<"parent,type,canonical,stabilizer\n";long long total=0;
    for(auto&[g,s]:seven){f<<-1<<","<<t<<","<<repr(g)<<","<<s<<"\n";total+=645120/s;}
    f.close();assert(f.good());cout<<seven.size()<<" classes representing "<<total<<" labelled graphs"<<endl;
}
