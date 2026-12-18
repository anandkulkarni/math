import Std
theorem split (a b x y s : Nat) (ha : 1 ≤ a) (hab : a ≤ b) (hn : 5 ≤ a+b)
 (small : a ≤ 2 → x ≤ 4*a-1)
 (left : 3 ≤ a → x+s ≤ 4*a)
 (right : y+s ≤ 4*b)
 (leq : 3 ≤ a → x+s = 4*a → a%3 = 0 ∨ (a=4 ∧ 0<s))
 (req : y+s = 4*b → b%3 = 0 ∨ (b=4 ∧ 0<s)) :
 x+y+s ≤ 4*(a+b) ∧ (x+y+s = 4*(a+b) → (a+b+3)%3 = 0) := by
 omega
theorem seven (x y s : Nat) (hx : x ≤ 7) (hy : y ≤ 7)
 (h : x+s ≤ 9) (g : y+s ≤ 9) :
 x+y+s ≤ 16 ∧ (x+y+s = 16 → x=7 ∧ y=7 ∧ s=2) := by
 omega
#print axioms split
#print axioms seven
