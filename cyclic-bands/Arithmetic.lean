import Std
/-! Numerical deductions in the cyclic band argument. The hypotheses in
'from_lifts' and 'cyclic_formula' are supplied by the combinatorial argument
in the note, not taken as axioms in this file. -/
namespace Bands

theorem from_lifts (d w : Nat)
    (h : ∀ t : Nat, 0 < t → t * w ≤ (t + 1) * (2 * d)) :
    w ≤ 2 * d := by
  let t := 2 * d + 1
  have h₁ := h t (by unfold t; omega)
  apply Nat.le_of_not_gt
  intro bad
  have h₂ := Nat.mul_le_mul_left t (show 2 * d + 1 ≤ w by omega)
  rw [Nat.mul_add, Nat.mul_one] at h₂
  rw [Nat.add_mul t 1 (2 * d), Nat.one_mul] at h₁
  omega

theorem cyclic_formula (k d : Nat) (hk : 6 ≤ k)
    (upper : d ≤ max (2 * (k-1) / 3 + 1) ((k+1)/2 + 1))
    (lifts : ∀ t : Nat, 0 < t → t * (k + k / 3) ≤ (t + 1) * (2 * d)) :
    d = (2*k + 1) / 3 := by
  have lower := from_lifts d (k + k / 3) lifts
  omega

theorem ratio_bound (k : Nat) (hk : 6 ≤ k) :
    5 * (2 * (k/2)) ≤ 8 * ((2*k + 1) / 3) ∧
    (5 * (2 * (k/2)) = 8 * ((2*k + 1) / 3) ↔ k = 8) := by
  by_cases h : 9 ≤ k
  · have hs : 5 * k < 8 * ((2*k+1)/3) := by omega
    have hu : 5 * (2 * (k/2)) ≤ 5 * k := by omega
    have hlt := Nat.lt_of_le_of_lt hu hs
    exact ⟨Nat.le_of_lt hlt, iff_of_false (Nat.ne_of_lt hlt) (by omega)⟩
  · have hx : k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hx with e | e | e <;> subst k <;> decide
#print axioms cyclic_formula
#print axioms ratio_bound
end Bands
