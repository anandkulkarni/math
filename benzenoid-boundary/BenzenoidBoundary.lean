import Std
/- Colors in F₂², represented by four constructors. -/
inductive Hue where | zero | a | b | c
  deriving DecidableEq, Repr
open Hue
def step : Hue → Hue → Hue
| zero, x => x
| x, zero => x
| a,b | b,a => c
| b,c | c,b => a
| c,a | a,c => b
| _,_ => zero
theorem closed_star (x y : Hue) :
    y=x ∨ y=step x a ∨ y=step x b ∨ y=step x c := by
  cases x <;> cases y <;> decide
theorem face (x : Hue) : step (step (step x a) b) c = x := by
  cases x <;> decide
theorem same_missing (x edge p q : Hue)
    (h : edge ≠ zero ∧ p ≠ zero ∧ q ≠ zero ∧ edge ≠ p ∧ edge ≠ q ∧ p ≠ q) :
    step x p = step (step x edge) q := by
  cases x <;> cases edge <;> cases p <;> cases q <;> simp_all [step]
-- e22 ≥ 6, each of two alternating matchings contains at most t edges.
theorem boundary (n m f b e22 e33 t g d0 d1 d2 d3 : Nat)
    (eu : n + f = m + 1) (degree : 2*m + b = 3*n)
    (turn : e22 = e33+6) (matching : e22 ≤ 2*t)
    (budget : d0+d1+d2+d3+t ≤ n+b)
    (h0 : g ≤ d0) (h1 : g ≤ d1) (h2 : g ≤ d2) (h3 : g ≤ d3) :
    2*g+2*f ≤ m := by omega
#print axioms boundary

theorem corrected (n b t g d0 d1 d2 d3 : Nat)
    (budget : d0+d1+d2+d3+t ≤ n+b)
    (h0 : g ≤ d0) (h1 : g ≤ d1) (h2 : g ≤ d2) (h3 : g ≤ d3) :
    4*g+t ≤ n+b := by omega
#print axioms closed_star
#print axioms face
#print axioms same_missing
#print axioms corrected
