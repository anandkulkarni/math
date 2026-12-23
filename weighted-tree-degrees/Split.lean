import Std
-- Each internal node stores its coefficient for the chosen subtotal.
-- A leaf stores the unnormalized weight of the chosen degree.
inductive Outcome where
  | leaf (w : Nat)
  | fork (c : Nat) (l r : Outcome)
namespace Outcome
def mass : Outcome → Nat
  | leaf w => w
  | fork c _ _ => c
def weight : Outcome → Nat
  | leaf w => w
  | fork _ l r => weight l * weight r
-- Product of the split probabilities, with no fraction reduction.
def num : Outcome → Nat
  | leaf _ => 1
  | fork _ l r => (mass l * mass r) * (num l * num r)
def den : Outcome → Nat
  | leaf _ => 1
  | fork c l r => c * (den l * den r)
theorem cancellation (t : Outcome) : mass t * num t = weight t * den t := by
  induction t with
  | leaf w => simp [mass, num, weight, den]
  | fork c l r hl hr =>
    change c * ((mass l * mass r) * (num l * num r)) = (weight l * weight r) * (c * (den l * den r))
    calc
      _ = c * ((mass l * num l) * (mass r * num r)) := by ac_rfl
      _ = c * ((weight l * den l) * (weight r * den r)) := by rw [hl, hr]
      _ = _ := by ac_rfl
#print axioms cancellation
end Outcome
