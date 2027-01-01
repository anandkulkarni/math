import Std
-- Coefficients in ascending order. Empty means the zero polynomial.
abbrev Poly := List Int
def plus : Poly → Poly → Poly
| [], q => q
| p, [] => p
| a::p,b::q => (a+b)::plus p q
def mul : Poly → Poly → Poly
| [], _ => []
| a::p, q => plus (q.map (a*·)) (0::mul p q)
def path : Nat → Poly
| 0 => [1]
| 1 => [1]
| i+2 => plus (path (i+1)) (0::path i)
def coefficients (h b c d : Nat) : Poly :=
  let p := b+c+d
  let a := mul (mul (path 2) (path 2)) (path (h+p-6))
  let y := mul (path p) (path (h-2))
  let q := if d == 1 then [] else path (d-2)
  let tail := plus (path (h+d-2)) (0::mul (path (h-2)) q)
  plus (plus a (y.map (-·))) (0::mul (mul (path (b-1)) (path (c-1))) tail)
def casesOK : Bool :=
  [3,5,6].all fun h => [1,2].all fun b => [1,2].all fun c =>
    [1,2].all fun d => (coefficients h b c d).all (fun i => decide (0 ≤ i))
theorem forkCases : casesOK = true := by decide +kernel
#print axioms forkCases

-- Lower sums after the analytic change of variables.
-- Homogeneous evaluation. The common denominator for A, B, C is D^(n+6).
def D : Int := 1024^2
def geom (x : Int) (j : Nat) : Int :=
  ((List.range j).foldl (fun (s,p) _ => (x*s+p,p*D)) ((0,1) : Int × Int)).1
def bval (x : Int) (n h : Nat) := (D^(n-h+1)+x^(n-h+1))*geom x (h-1)*D^7
def den (x : Int) (n h : Nat) :=
  D*(D+x)*geom x (n+1)*D^5+x*bval x n h
def shape (x : Int) := (D^2-D*x+x*x)^2
def bound (n i : Nat) : Int :=
  let h := 2*(n/4)+1
  let j := if n == 23 then n+1 else n-5
  let a : Int := (i:Int)^2
  let b : Int := ((i:Int)+1)^2
  let c := max (shape a) (shape b) * (D+b)*geom b j * D^(n+2-j)
  let v := bval a n h - c
  if v ≥ 0 then 1000000*v*(D+a) / den b n h else 1000000*v*(D+b) / den a n h
def total (n : Nat) := (List.range 1024).foldl (fun s i => s + bound n i) 0
theorem intervals : [7,9,11,13,15,17,19,21,23].map total =
    [71674587,78261402,25795687,42731229,19579053,31056147,17600476,25602735,3592243] := by
  native_decide
#print axioms intervals
