// Standalone replay by event fronts and independently checked arrival equations.
// c++ -std=c++17 -O3 replay.cpp -o replay && ./replay gray.csv
#include <algorithm>
#include <cctype>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
void check(bool q){if(!q)throw runtime_error("failed certificate");}
int main(int argc,char**argv) try {
 check(argc==2); ifstream f(argv[1]);string line;getline(f,line);check(line=="d,rounds,blue_hex");
 int prev=1,rows=0;
 const int ends[]={0,0,1,2,4,8,16,32,64,128,256,512,1024,2048,4096};
 while(getline(f,line)){
   stringstream ss(line);string a,b,c;
   getline(ss,a,',');getline(ss,b,',');getline(ss,c);
   int d=stoi(a),t=stoi(b);check(d>=2&&d<=14);
   check(a==to_string(d)&&b==to_string(t)&&line==a+","+b+","+c);
   if(d!=prev){
     check(d==prev+1&&rows==ends[prev]);
     if(prev>=2){cout<<"Q"<<prev<<" [1,"<<rows<<"] verified"<<endl;}
     rows=0;prev=d;
   }
   ++rows;check(t==rows);
   int n=1<<d;check(c.size()<=size_t(n/4));vector<int> birth(n,-1), white(n,d),active,next;
   reverse(c.begin(),c.end());int blue=0;
   for(unsigned j=0;j<c.size();++j){
     char g=c[j];check(isxdigit(static_cast<unsigned char>(g)));
     int v=isdigit(g)?g-'0':tolower(g)-'a'+10;
     for(int k=0;k<4;++k)if((v>>k)&1){
       int x=j*4+k;birth[x]=0;blue++;
       for(int i=0;i<d;i++)--white[x^(1<<i)];
     }
   }
   check(blue==n/2);
   for(int i=0;i<n;i++)if(birth[i]==0&&white[i]==1)active.push_back(i);
   int round=0,single=0,tail=0,last=0;
   vector<int> marked(n);
   while(blue<n){
     vector<int> targets;
     for(int x:active)if(white[x]==1){
       check(birth[x]>=0);
       for(int j=0;j<d;++j){
         int y=x^(1<<j);
         if(birth[y]<0&&!marked[y]){targets.push_back(y);marked[y]=1;}
       }
     }
     check(!targets.empty());next.clear();
     if(targets.size()==1)single++;
     tail=last;last=targets.size();
     for(int x:targets)birth[x]=round+1;
     for(int x:targets){
       ++blue;
       for(int j=0;j<d;j++){int y=x^(1<<j);if(--white[y]==1&&birth[y]>=0)next.push_back(y);}
       if(white[x]==1)next.push_back(x);
     }
     active.swap(next);++round;
   }
   check(round==t);
   // No blue vertex could have moved sooner. Independently of the event data,
   // every new timestamp is one plus the earliest ready closed neighborhood.
   for(int v=0;v<n;v++)if(birth[v]){
     int best=n;
     for(int j=0;j<d;j++){
       int x=v^(1<<j), ready=birth[x];
       for(int k=0;k<d;k++)if(k!=j)ready=max(ready,birth[x^(1<<k)]);
       best=min(best,ready);
     }
     check(birth[v]==best+1);
   }
   if(t==(1<<(d-2)))cout<<"Q"<<d<<" endpoint "<<t<<", singleton rounds "<<single<<", final two waves "<<tail<<"+"<<last<<endl;
 }
 check(prev==14&&rows==ends[prev]);
 cout<<"Q"<<prev<<" [1,"<<rows<<"] verified. All 8191 starts verified."<<endl;
}
catch (const exception& e){ cerr<<"Replay rejected: "<<e.what()<<endl;return 1; }
