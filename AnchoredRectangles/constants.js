function checkBounds() {
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
class Q {
constructor(a,b=1n){if(a instanceof Q)return a
let n=BigInt(a),d=BigInt(b),g=gcd(n,d)*(d<0n?-1n:1n);if(!d)throw Error('zero');this.n=n/g;this.d=d/g}
p(x){let v=new Q(x);return new Q(this.n*v.d+this.d*v.n,v.d*this.d)}
s(x){return this.p(new Q(x).m(-1))}
m(x){let v=new Q(x);return new Q(this.n*v.n,this.d*v.d)}
div(x){let v=new Q(x);return this.m(new Q(v.d,v.n))}
e(x){return new Q(this.n**BigInt(x),this.d**BigInt(x))}
f(){return Number(this.n*10n**16n/this.d)/1e16}
}
const q=(n,d=1)=>new Q(n,d), R=q(137,25),k=q(1).div(R),theta=q(23,25),b=R.p(k).div(2),a=b.p(1),v=q(56,81),T=R.m(q(255,100)),m=theta.m(R).div(2),one=q(1)
// Logarithm and coverage
let lo=q(0);for(let i=1;i<=79;i+=2)lo=lo.p(v.e(i).m(2).div(i))
let hi=lo.p(v.e(81).m(2).div(81).div(one.s(v.e(2))))
let small=q(17011050,10000000),big=q(17011060,10000000),delta=b.m(small).s(R.s(k).div(2)),guarantee=b.s(q(1,2)).p(theta.m(k).div(2)).div(one.p(k).p(b.m(big)))
let tests=[]
function gt(x,y){let s=x.s(y);if(s.n<=0n)throw Error('failed test '+tests.length+' '+x.f()+' vs '+(new Q(y)).f());tests.push(s.f())}
gt(lo,small)
gt(big,hi)
gt(delta,b.s(1).p(theta.m(k).m(2)))
gt(guarantee,q(402616,1000000))
// Box-side estimates
gt(a.p(delta),a.div(one.s(k)))
gt(one.p(k),k.m(6))
gt(one.s(k).m(11),a.m(2).p(one.s(theta).div(3)).p(q(1,6)))
gt(a.div(11),k.div(3))
// Prefix deficits and full support
gt(q(217,1000),theta.m(k).m(T.s(R).e(2)).div(T.m(4)))
gt(delta.s(b).p(1).p(b.s(1).div(T)),q(46,100))
let A=one.s(k).s(theta.m(k)).div(2),B=theta.m(k).m(q(3,2)).s(one.s(k)).s(q(217,1000)),C=one.s(k).div(2).p(b.s(1).div(T))
gt(A,q(32,100))
gt(A.m(C).m(4).s(B.e(2)),q(8,100))
// Exterior steps
gt(R.s(k),theta.m(q(26,10)));let w=R.m(2)
gt(w.p(one.div(w)).div(2).s(b),theta.m(k).m(w.p(1)))
gt(one.s(one.div(w.e(2))).div(2),theta.m(k))
w=T.div(2)
gt(w.s(R).div(w.p(1)),q(188,1000))
gt(w.s(k).div(theta.m(w.p(1))),theta)
gt(T,theta.p(k).div(one.s(theta)))
gt(R.div(2).s(1),one.s(theta).div(theta))
gt(theta.m(R),q(225,100))
gt(theta.m(2).m(R).m(q(188,1000)),q(1188,1000).e(2))
// Single support endpoint
gt(R.e(3).m(4).m(delta).s(R.s(1).e(2).m(2).m(R.e(2).s(R))).s(R.s(1).e(3).m(4)),81)
gt(R.e(2).s(3).s(m.m(8)),6)
gt(R.e(2),m.m(10))
gt(R.e(2).s(R).s(1),theta.m(R).m(4))
gt(R.e(2).s(theta.m(R)),theta.m(R).m(4).p(1))
for(let s of [q(0),q(3,5)])gt(R.e(2).m(one.p(s)).p(18).m(24).s(s.p(2).e(2).m(m).p(21).e(2)),130)
let s=q(3,5),l=R.m(2).p(3),h=R.e(2).s(R.m(3)).s(5),j=R.e(2).s(R)
gt(one.s(l.m(s)).p(h.m(s.e(2))).p(j.m(s.e(3))),0)
gt(h.m(s).m(2).p(j.m(3).m(s.e(2))),l)
gt(h,0)
// Conversion to Number is only for reporting after exact comparisons.
return {count:tests.length,lo:lo.f(),hi:hi.f(),coverageLowerBound:guarantee.f(),minMargin:Math.min(...tests)}
}
console.log(checkBounds())

