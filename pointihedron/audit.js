// Run with Node.js as a standalone check. Vertices are numbered from zero.
// A dissection stores sorted diagonals and the bit mask of its marked face.
// Each graph vertex is paired with the number of required ear visits so far.
// Buffer sizes below support m at most 12.
function audit(n) {
 if(!Number.isInteger(n)||n<4||n>12) throw Error("4 <= n <= 12 required")
 const edge=(i,j)=>Math.min(i,j)*n+Math.max(i,j)
 const boundary=(i,j)=>Math.abs(i-j)===1||Math.abs(i-j)===n-1
 const before=i=>(i+n-1)%n, after=i=>(i+1)%n
 const full=(1<<n)-1
 function fan(x) {let e=[];for(let i=0;i<n;i++)if(i!==x&&!boundary(x,i))e.push(edge(i,x));return e}
 const verts=Array.from({length:n},(_,i)=>i)
 const bits=mask=>verts.filter(i=>mask&(1<<i))
 function encode(es,mask) {return String.fromCharCode(mask,...es.sort((a,b)=>a-b))}
 const start=encode(fan(0),0),end=encode(fan(n-1),0)
 const offsets=new Uint32Array(320000),adj2=new Uint32Array(5000000);let sz=0;const states=[start],pos=new Map([[start,0]]),adj=[],ears=[]
 for(let k=0;k<states.length;k++){
  const [mask,...diags]=Array.from(states[k],ch=>ch.charCodeAt(0))
  const has=(i,j)=>boundary(i,j)||diags.includes(edge(i,j))
  const nei=[]
  const add=(E,m)=>{
   const t=encode(E,m)
   if(!pos.has(t)){pos.set(t,states.length);states.push(t)}
   nei.push(pos.get(t))
  }
  const marked=bits(mask)
  const opposite=new Map()
  let ear=0
  if(mask)for(let i=0;i<marked.length;i++)opposite.set(edge(marked[i],marked[(i+1)%marked.length]),[-1])
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(has(a,b))for(let c=b+1;c<n;c++)if(has(b,c)&&has(a,c)){
   let f=(1<<a)|(1<<b)|(1<<c)
   if(mask===f)continue
   if(!mask)add(diags.slice(),f)
   for(let [r,s,t] of [[a,b,c],[b,c,a],[c,a,b]]){
     if(boundary(r,s)&&boundary(s,t))ear|=1<<s
     let e=edge(r,s)
     if(!opposite.has(e))opposite.set(e,[])
     opposite.get(e).push(t)
   }
  }
  if(marked.length===3)add(diags.slice(),0)
  if(marked.length>=4)for(let i=0;i<marked.length;i++){
    add([...diags,edge(marked[(i+marked.length-1)%marked.length],marked[(i+1)%marked.length])],mask^(1<<marked[i]))
  }
  for(const e of diags){
   let E=diags.filter(z=>z!==e),O=opposite.get(e)
   if(O.length!==2)throw Error('invalid')
   if(O[0]===-1)add(E,mask|(1<<O[1]))
   else add([...E,edge(...O)],mask)
  }
  offsets[k]=sz;adj2.set(nei,sz);sz+=nei.length;offsets[k+1]=sz;ears.push(ear)
 }
 if(sz>adj2.length||states.length>=offsets.length)throw Error("capacity");const N=states.length
 const seen=new Uint8Array(N*(n+1)),queue=new Uint32Array(N*(n+1))
 let top=1,head=0,tail=1,d=0
 seen[0]=1
 while(head<top){
  const z=queue[head++],idx=z%N,i=Math.floor(z/N)
  if(i===n&&idx===pos.get(end))return {n,states:N,d,predicted:Math.min(5*n-15,4*n-4)}
  for(let v of adj2.subarray(offsets[idx],offsets[idx+1])){
   const w=v+N*(i+((ears[v]>>i)&1))
   if(!seen[w]){queue[top++]=w;seen[w]=1}
  }
  if(head===tail){d++;tail=top}
 }
 throw Error('no result')
}
console.log(audit(12))
