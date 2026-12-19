"""Rebuild the tables and check all mixed forms at equal areas."""
import subprocess, tempfile
from pathlib import Path
s=Path("ThirtyTwo.cpp").read_text()
needle="mixed();F[31]"
assert s.count(needle)==1
s=s.replace(needle,r'''mixed();
 I mn=2*S;
 for(int j=4;j<=14;j++)for(int k=4;k<=14;k++)for(int i=0;i<lens[j][k];i++){
   auto f=mix[j][k][i];
   mn=min(mn,f.a+f.b+f.c);
 }
 printf("mixed minimum %lld\n",mn);
 assert(mn==107105961);
 exit(0);
 F[31]''')
with tempfile.TemporaryDirectory() as temp:
    exe=Path(temp)/'forms'
    subprocess.run(['clang++','-std=c++17','-O3','-x','c++','-','-o',str(exe)],input=s,text=True,check=True)
    subprocess.run([exe],check=True)
