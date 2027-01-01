import Std

namespace ExtremeLetters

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

def bannedB (a b c : Pair) : Bool :=
  occurs a b c a || occurs a b a c || occurs b a c b || occurs b b c a

def bannedD (a b c : Pair) : Bool :=
  occurs a c a b || occurs b a c b || occurs b b a c || occurs c b c a

/- FIFO implies that the last letter opened also closes last. Inserting
it means choosing a gap after all previous openings and a rank among
the old letters, and appending the last closing. Deletion and rank
standardization recover a unique parent. Any new forbidden subsequence
uses the inserted rank and two old ranks. -/
abbrev Test := Pair → Pair → Pair → Bool

def admissible (forbidden : Test) (old : Array Pair) (x : Pair) (rank : Nat) : Bool := Id.run do
  for i in [:old.size] do
    for j in [i+1:old.size] do
      let a := old[i]!
      let b := old[j]!
      let bad := if rank ≤ i then forbidden x a b
                 else if rank ≤ j then forbidden a x b
                 else forbidden a b x
      if bad then return false
  return true

def walk (forbidden : Test) : Nat → Array Pair → Nat → Nat
  | 0, _, _ => 1
  | steps+1, w, start => Id.run do
    let mut total := 0
    let last := 2*w.size + 1
    for gap in [start:last] do
      let old := w.map fun p => (p.1, if p.2 < gap then p.2 else p.2 + 1)
      let x := (gap, last)
      for rank in [:w.size+1] do
        if admissible forbidden old x rank then
          total := total + walk forbidden steps (old.insertIdx! rank x) (gap + 1)
    return total

def count (forbidden : Test) (n : Nat) := walk forbidden n #[] 0

/- Truncated coefficient lists in ascending degree. -/
def conv (p q : List Nat) (n : Nat) : Nat :=
  ((List.range (n+1)).map fun i => p.getD i 0 * q.getD (n-i) 0).sum

def catalan : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let c := catalan n
    c ++ [conv c c n]

/- K = z(1+z)C. Positive-degree coefficients are obtained from
B + K = 1 + 2KB and D = 1 + KD + z²C. -/
def predictions (c k : List Nat) : Nat → List Nat × List Nat
  | 0 => ([1], [1])
  | n+1 =>
    let (b, d) := predictions c k n
    let nextB := 2 * conv k b (n+1) - k.getD (n+1) 0
    let nextD := conv k d (n+1) + (0 :: c).getD n 0
    (b ++ [nextB], d ++ [nextD])

def formulas (n : Nat) :=
  let c := catalan n
  let k := 0 :: List.zipWith (· + ·) c (0 :: c)
  predictions c k n

theorem through_seven :
    ((List.range 8).map (count bannedB), (List.range 8).map (count bannedD)) =
    formulas 7 := by native_decide

theorem six : ((formulas 6).1.getD 6 0, (formulas 6).2.getD 6 0) =
    (946, 300) := by decide

#print axioms occurs_iff
#print axioms through_seven
#print axioms six

end ExtremeLetters
