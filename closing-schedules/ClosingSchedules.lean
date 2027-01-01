import Std

namespace ClosingSchedules

/- A projected word stores both positions of each letter, ordered by
letter rank. To find a subsequence take the earliest first entry and
the latest last entry, then greedily take the first available b. -/
abbrev Pair := Nat × Nat

def occurs (a b c d : Pair) : Bool :=
  let j := if a.1 < b.1 then b.1 else b.2
  a.1 < j && ((j < c.1 && c.1 < d.2) || (j < c.2 && c.2 < d.2))

/- For arbitrary occurrence positions, this greedy test is equivalent
to the definition by four increasing indices. -/
def atPos (p : Pair) (i : Nat) : Prop := i = p.1 ∨ i = p.2

theorem occurs_iff (a b c d : Pair) (ha : a.1 < a.2) (hb : b.1 < b.2)
    (hd : d.1 < d.2) :
    occurs a b c d = true ↔
    ∃ i j k l, atPos a i ∧ atPos b j ∧ atPos c k ∧ atPos d l ∧
                 i < j ∧ j < k ∧ k < l := by
  simp only [occurs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  let t := if a.1 < b.1 then b.1 else b.2
  have ht : atPos b t := by unfold atPos t; split <;> simp
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨a.1, t, c.1, d.2, Or.inl rfl, ht, Or.inl rfl, Or.inr rfl, h, h'⟩
    · exact ⟨a.1, t, c.2, d.2, Or.inl rfl, ht, Or.inr rfl, Or.inr rfl, h, h'⟩
  · rintro ⟨i,j,k,l,hi,hj,hk,hl,hij,hjk,hkl⟩
    unfold atPos at hi hj hk hl
    split <;> omega

def forbidden (a b c : Pair) : Bool :=
  occurs a a b c || occurs b a a c || occurs b c a a

/- FIFO implies that the last letter opened also closes last. Inserting
it means choosing a gap after all previous openings and a rank among
the old letters, and appending the last closing. Deletion and rank
standardization recover a unique parent. Any new forbidden subsequence
uses the inserted rank and two old ranks. -/
def admissible (old : Array Pair) (x : Pair) (rank : Nat) : Bool := Id.run do
  for i in [:old.size] do
    for j in [i+1:old.size] do
      let a := old[i]!
      let b := old[j]!
      let bad := if rank ≤ i then forbidden x a b
                 else if rank ≤ j then forbidden a x b
                 else forbidden a b x
      if bad then return false
  return true

def walk : Nat → Array Pair → Nat → Nat
  | 0, _, _ => 1
  | steps+1, w, start => Id.run do
    let mut total := 0
    let last := 2*w.size + 1
    for gap in [start:last] do
      let old := w.map fun p => (p.1, if p.2 < gap then p.2 else p.2 + 1)
      let x := (gap, last)
      for rank in [:w.size+1] do
        if admissible old x rank then
          total := total + walk steps (old.insertIdx! rank x) (gap + 1)
    return total

def count (n : Nat) := walk n #[] 0

/- For n = k + 3, the k interior positions a = 2,...,n-2
contribute 7,...,k+6. This sum is independent of the finite check. -/
def interior : Nat → Nat
  | 0 => 0
  | k+1 => interior k + (k + 7)

theorem twice_interior (k : Nat) : 2 * interior k = k*k + 13*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [interior, Nat.succ_mul, Nat.mul_succ, Nat.mul_add]
    omega

def positions (k : Nat) := 3 + interior k + ((k+3) + 2) + (k+3)

theorem sum_formula (k : Nat) :
    positions k = ((k+3)*(k+3) + 11*(k+3) - 20) / 2 := by
  have h := twice_interior k
  symm
  apply Nat.div_eq_of_eq_mul_right (by decide)
  simp only [positions, Nat.add_mul, Nat.mul_add]
  omega

def prediction (n : Nat) :=
  if n < 3 then [1,1,4].getD n 0 else (n*n + 11*n - 20) / 2

theorem through_eight :
    (List.range 9).map count = (List.range 9).map prediction := by native_decide

#print axioms occurs_iff
#print axioms sum_formula
#print axioms through_eight

end ClosingSchedules
