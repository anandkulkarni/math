// Check the explicit shortcut using exact integer coordinates and predicates.
// Run with Node.js 18+ or any ES2020 JavaScript engine. No dependencies.
// The ordinary lower bound is analytic. This checks its input triangulations,
// the two projection maps and all local exchanges on the upper-bound path.
function verify(m = 12, L = 3*m - 9) {
  function check(condition, detail = 'failed check') {
    if (!condition) throw Error(detail)
  }
  check(Number.isSafeInteger(m) && m >= 12 && Number.isSafeInteger(L) && L >= 3*m-9)
  const I = Array.from({length:m}, (_,i) => i+1)
  const x = {}, y = {}, Z = {}
  for (const i of I) {
    x[i] = 'x'+i
    y[i] = 'y'+i
    Z[i] = Array.from({length:L}, (_,j) => 'z'+i+'_'+(j+1))
  }
  const q = Z[1][L-1], p = 'p'
  const boundary = [x[m],x[1],...Z[1],...Z[m],y[m],y[1]]
  for (let i=2;i<m;i++) boundary.push(x[i], ...Z[i], y[i])
  const n = boundary.length, N = BigInt(n)
  check(new Set(boundary).size === n && n === m*(L+2))
  const xy = new Map(boundary.map((name,i) => [name,[12n*BigInt(i),12n*BigInt(i)**2n]]))
  xy.set(p,[6n*N,4n*N*N+1n])
  // Any chord at the abscissa of p has ordinate divisible by six.
  check(xy.get(p)[1] % 6n !== 0n)
  function area(a,b,c) {
    const [u,v]=xy.get(a), [s,t]=xy.get(b), [h,k]=xy.get(c)
    return (s-u)*(k-v)-(t-v)*(h-u)
  }
  const key = (...a) => a.sort().join(',')
  const consecutive = list => list.slice(1).map((v,i)=>[list[i],v])
  const fan = list => consecutive(list.slice(1)).map(([a,b])=>[list[0],a,b])
  const X = I.map(i=>x[i]), Y = [y[m], ...I.slice(0,-1).map(i=>y[i])]
  const start = fan(X), target = fan(Y), stages = [], baseline = new Set()
  for (const i of I) {
    const a = i===1 ? x[m] : y[i-1], b = i===m ? y[1] : x[i+1]
    const chain = [x[i], ...i===m?[q]:[], ...Z[i], y[i]]
    stages.push({a,b,chain})
    start.push(...fan([b, ...chain.slice(i===m ? 1 : 0)]))
    target.push(...fan([a, ...i===1 ? chain.slice(0,-1) : chain]))
    for (const v of chain.slice(-L-2,-1)) baseline.add(key(v,b))
  }
  const blocks=[boundary.slice(0,2*(L+2))]
  for(let i=2;i<m;i++) blocks.push([x[i], ...Z[i], y[i]])
  for(let i=0;i<blocks.length;i++) {
    const u=blocks[i][0],v=blocks[(i+2)%blocks.length].at(-1)
    check(area(u,v,p)>0n, 'p in excluded cap')
  }
  function disk(triangles) {
    const sides = new Map()
    const faces = new Set()
    function add(a,b,c) {
      check(area(a,b,c)!==0n && !faces.has(key(a,b,c)))
      faces.add(key(a,b,c))
      for (const [u,v,w] of [[a,b,c],[b,c,a],[c,a,b]]) {
        const e=key(u,v)
        if (!sides.has(e)) sides.set(e,new Set())
        const F=sides.get(e)
        for (const t of F) check(area(u,v,t)*area(u,v,w)<0n,'overlap')
        F.add(w)
        check(F.size<=2)
      }
    }
    function remove(a,b,c) {
      check(faces.delete(key(a,b,c)))
      for (const [u,v,w] of [[a,b,c],[b,c,a],[c,a,b]]) {
        const e=key(u,v), f=sides.get(e)
        check(f.delete(w))
        if (!f.size) sides.delete(e)
      }
    }
    let sum=0n
    for (const t of triangles) {
      add(...t)
      const d=area(...t)
      sum+=d>0n ? d : -d
    }
    const perimeter=new Set(consecutive([...boundary,boundary[0]]).map(e=>key(...e)))
    check(faces.size===n-2 && sides.size===2*n-3)
    for (const [e,f] of sides) check(f.size===(perimeter.has(e)?1:2))
    check(sum===fan(boundary).reduce((s,t)=>s+area(...t),0n))
    return {sides,faces,add,remove}
  }
  const A = disk(start), B = disk(target), M = m*(L+1)
  check([...A.sides.keys()].filter(e=>!B.sides.has(e)).length===n-3)
  check(baseline.size===M)
  for (const e of baseline) check(A.sides.has(e) && !B.sides.has(e))
  const early={}
  for(const i of I) for(const v of [x[i],...Z[i],y[i]]) early[v]=i
  for(const v of [...Z[m],y[m]]) early[v]=1
  const late={...early}
  for(const v of [x[1],...Z[1],...Z[m],y[m]]) late[v]=m
  function project(edges,labels) {
    const D=new Set()
    for(const e of edges) {
      const [a,b]=e.split(',').map(v=>labels[v])
      if(Math.abs(a-b)>1 && Math.abs(a-b)<m-1) D.add(key(a,b))
    }
    return D
  }
  const U=project(A.sides.keys(),early), V=project(B.sides.keys(),late)
  check(U.size===m-3 && V.size===m-3)
  for(let i=3;i<m;i++) check(U.has(key(1,i)) && V.has(key(m,i-1)))
  check(!project(baseline,early).size)
  const later=project(baseline,late)
  check(later.size===1 && later.has(key(2,m)))
  check(new Set(stages.map(({a,b}) => key(a,b))).size===m)
  for (const i of I) {
    const {a,b}=stages[i-1], map=i===1?early:late
    check(key(map[a],map[b])===key(i===1?m:i-1,i===m?1:i+1))
    check(!A.sides.has(key(a,b)) && !B.sides.has(key(a,b)))
    for(const [c,d] of consecutive(Z[i])) {
      check(A.sides.get(key(c,d)).has(b))
      check(B.sides.get(key(c,d)).has(a))
    }
  }
  const moves=[]
  function flip(a,b,c,d) {
    check(A.sides.has(key(a,b)) && !A.sides.has(key(c,d)))
    check(area(a,b,c)*area(a,b,d)<0n && area(c,d,a)*area(c,d,b)<0n)
    A.remove(a,b,c)
    A.remove(a,b,d)
    A.add(c,d,a)
    A.add(c,d,b)
    moves.push(['flip',a,b,c,d])
  }
  function around(roots,inserting) {
    const F=fan(roots)
    const inside=F.filter(([a,b,c])=>area(a,b,p)>0n && area(b,c,p)>0n && area(c,a,p)>0n)
    check(inside.length===1)
    const t=inside[0], i=F.indexOf(t)
    const seq=F.slice(0,i).reverse().map(([a,b,c])=>[a,c,p,b])
    seq.push(...F.slice(i+1).map(([a,b,c])=>[a,b,p,c]))
    const pairs=consecutive([...t,t[0]])
    if(inserting) {
      A.remove(...t)
      for(const [a,b] of pairs) A.add(a,b,p)
      moves.push(['insert',...t])
      for (const move of seq) flip(...move)
    } else {
      for (const [a,b,c,d] of seq.reverse()) flip(c,d,a,b)
      check([...A.faces].filter(f=>f.split(',').includes(p)).length===3)
      for(const [a,b] of pairs) A.remove(a,b,p)
      A.add(...t)
      moves.push(['remove',...t])
    }
  }
  around(X,true)
  for (const i of I) {
    const {a,b,chain}=stages[i-1]
    flip(p,x[i],a,b)
    for(const [c,d] of consecutive(chain)) flip(c,b,a,d)
    flip(a,b,p,y[i])
  }
  around(Y,false)
  check(A.faces.size===B.faces.size && [...A.faces].every(f=>B.faces.has(f)))
  const upper=moves.length, lower=Math.min(n-3+L-1+m-1,M+1+5*(m-3))
  check(upper===M+4*m-3 && lower-upper===m-11)
  // Independent ordinary walk: fan 1 to fan m. Visit the intermediate
  // ears by flipping a spoke and back. Take the fan at 1 for the last ear.
  const shortPath=moves.splice(0)
  Object.assign(A,disk(start))
  const R=[null,...X]
  function transfer(i) {
    const {a,b,chain}=stages[i-1]
    check(A.sides.has(key(a,b)))
    for (const [c,d] of consecutive(chain)) flip(c,b,a,d)
    R[i]=y[i]
  }
  function fanM() {
    for (let j=m-1;j>=3;j--) flip(R[1],R[j],R[m],R[j-1])
  }
  fanM()
  transfer(1)
  for (let i=2;i<=m-2;i++) {
    flip(R[i],R[m],R[i-1],R[i+1])
    transfer(i)
    flip(R[i-1],R[i+1],R[i],R[m])
  }
  transfer(m-1)
  for (let j=2;j<=m-2;j++) flip(R[m],R[j],R[1],R[j+1])
  transfer(m)
  fanM()
  check(A.faces.size===B.faces.size && [...A.faces].every(f=>B.faces.has(f)))
  check(moves.length===M+1+5*(m-3) && moves.length===lower)
  return {summary:{m,L,n,checkedMoves:upper,ordinaryWalk:moves.length,lowerFromProof:lower,gap:lower-upper},
    boundary,coordinates:Object.fromEntries([...xy].map(([v,w])=>[v,w.map(String)])),
    start,target,moves:shortPath,ordinaryMoves:moves}
}

for(const [m,L] of [[12,27],[12,38],[13,41],[14,44],[20,51],[30,81]]) console.log(verify(m,L).summary)
