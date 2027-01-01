import Std
-- Polynomial identity after clearing denominators. X is a numerator, Z
-- its scale. This statement is for integers, with no division or square roots.
theorem gain (r X Z : Int) :
  (r+1)*Z*((r*Z-X)+(r-1)^2*(Z+X)) - r^2*(Z+X)*(r*Z-X) =
    (r*X-Z)^2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.mul_one, Int.one_mul,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc]
  omega
theorem denom (r X Z : Int) :
    (Z+X)*(r*Z-X)-r*Z^2 = X*((r-1)*Z-X) := by
  simp only [Int.pow_succ, Int.pow_zero, Int.mul_one, Int.one_mul,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc]
  omega
#print axioms gain

#print axioms denom
theorem baseline (n m : Int) :
    n*((n-1)+2*m*(n-2)) - 2*m*(n-1)^2 = n*(n-1)-2*m := by
  rw [show (2 : Int) = 1+1 from rfl]
  simp only [Int.pow_succ, Int.pow_zero, Int.mul_one, Int.one_mul,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm,
    Int.mul_left_comm, Int.mul_assoc]
  omega
#print axioms baseline
