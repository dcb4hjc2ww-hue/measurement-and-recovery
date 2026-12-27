#define INCLUDED_PLANES
#include "planes.cpp"
// Start from a CSV. Close under local stars, then coordinate groups for which
// the matching inequalities add up to equality. The output omits the input.
int main(int argc,char**argv){
    assert(argc==5);
    ifstream f(argv[1]);string line;assert(f.good());getline(f,line);
    int n=stoi(argv[2]),limit=stoi(argv[3]);assert(n>=2&&n<=6);
    while(getline(f,line)){
        auto r=fields(line);Graph g{};decode(g,r[2],7,0,true);validate(g);
        auto [a,s]=normalized(g);assert(!known.count(a));known[a]=s;todo.push_back(a);
    }
    ofstream data(argv[4]);assert(data.good());out=&data;data<<"parent,type,canonical,stabilizer\n";
    int enc=0;map<int,long long>slacks;
    while(!todo.empty() && known.size()<limit){
        auto g=todo.front();todo.pop_front();
        analyze(g,enc);
        for(int m=1;m<128;m++)if(pc(m)>=3&&pc(m)<=n){
            vector<Axis>X(pc(m));int q=0,loss=0;
            for(int t=m;t;t&=t-1)loss+=X[q++].init(g,t&-t,m);
            slacks[loss]++;
            if(loss)continue;
            for(auto& a:X){a.go(0,0,a.free);bound=max(bound,a.answers.size());}
            sort(X.begin(),X.end(),[](auto& a,auto& b){return a.answers.size()<b.answers.size();});
            ll before=hits;
            dfs(X,0,g,0,enc,0);
            assert(hits>before);classes[hits-before]++;
        }
        if(++enc%250==0){data.flush();cerr<<"processed "<<enc<<", reached "<<known.size()<<", visits "<<visits<<"\n";}
    }
    ll total=0;for(auto& [g,s]:known) total+=645120/s;
    cout<<"Checked "<<enc<<" reached "<<known.size()<<" pending "<<todo.size()<<" labelled "<<total<<endl;
    for(auto [k,v]:slacks)cout<<"Slack "<<k<<": "<<v<<"\n";
    for(auto [k,v]:classes)cout<<"Ways "<<k<<": "<<v<<"\n";
    cout<<"Fanout "<<bound<<" visits "<<visits<<" solutions "<<hits<<" changed "<<flips<<endl;
}
