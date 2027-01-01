import Std

namespace ConsecutiveTriples

/- Three simultaneously open letters supply abcabc. One of its
three cyclic starts gives one of the two compulsory patterns. -/
def monotone3 (x y z : Nat) : Prop := x < y ∧ y < z ∨ z < y ∧ y < x

theorem three_open (a b c : Nat) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    monotone3 a b c ∨ monotone3 b c a ∨ monotone3 c a b := by
  unfold monotone3
  omega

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

/- A bit for each pattern. Bits 0,...,3 represent the optional
1321, 2132, 2312, 3123. Bits 4,5 are 1231 and 3213. -/
def flags (a b c : Pair) : Nat :=
  (if occurs a c b a then 1 else 0) |||
  (if occurs b a c b then 2 else 0) |||
  (if occurs b c a b then 4 else 0) |||
  (if occurs c a b c then 8 else 0) |||
  (if occurs a b c a then 16 else 0) |||
  (if occurs c b a c then 32 else 0)

/- FIFO implies that the last letter opened also closes last. Inserting
it means choosing a gap after all previous openings and a rank among
the old letters, and appending the last closing. Deletion and rank
standardization recover a unique parent. Any new forbidden subsequence
uses the inserted rank and two old ranks. -/
def update (old : Array Pair) (x : Pair) (rank seen : Nat) : Nat := Id.run do
  let mut found := seen
  for i in [:old.size] do
    for j in [i+1:old.size] do
      let a := old[i]!
      let b := old[j]!
      found := found ||| (if rank ≤ i then flags x a b
                          else if rank ≤ j then flags a x b
                          else flags a b x)
      if found ≥ 16 then return found
  return found

def walk : Nat → Array Pair → Nat → Nat → Array Nat
  | 0, _, _, seen => #[seen]
  | steps+1, w, start, seen => Id.run do
    let mut total := #[]
    let last := 2*w.size + 1
    for gap in [start:last] do
      let old := w.map fun p => (p.1, if p.2 < gap then p.2 else p.2 + 1)
      let x := (gap, last)
      for rank in [:w.size+1] do
        let found := update old x rank seen
        if found < 16 then
          total := total ++ walk steps (old.insertIdx! rank x) (gap+1) found
    return total

def counts (n : Nat) : List Nat :=
  let masks := walk n #[] 0 0
  (List.range 16).map fun s => (masks.filter fun m => m &&& s == 0).size

/- Independently enumerate ordinary permutations and inspect *consecutive*
triples y,x,z to count the components for each forbidden subset. -/
def permutations : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (permutations n).flatMap fun p =>
    (List.range (n+1)).map fun i => p.insertIdx i n

def tripleFlag (y x z : Nat) : Nat :=
  if x < y then
    if y < z then 16 else if x < z then 1 else 4
  else
    if x < z then 2 else if y < z then 8 else 32

def triples : List Nat → Nat
  | y :: x :: z :: rest => tripleFlag y x z ||| triples (x :: z :: rest)
  | _ => 0

def components (s n : Nat) :=
  ((permutations n).filter fun p => triples p &&& (48 ||| s) == 0).length

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

/- Extract EGF coefficients by selecting the first component's labels. -/
def series (s : Nat) : Nat → List Nat
  | 0 => [1]
  | n+1 =>
    let f := series s n
    let terms := (List.range (n+1)).map fun i =>
      choose (n+1) (i+1) * components s (i+1) * f.getD (n-i) 0
    f ++ [terms.sum]

def predictions (n : Nat) := (List.range 16).map fun s => (series s n).getD n 0

theorem through_six :
    (List.range 7).map counts = (List.range 7).map predictions := by native_decide

theorem examples : series 0 6 = [1,1,4,22,162,1490,16448] ∧
    series 8 6 = [1,1,4,21,149,1319,14015] ∧
    (List.range 5).map (fun i => components 8 (i+2)) =
    (List.range 5).map (fun i => 1 + 2^i) := by native_decide

#print axioms occurs_iff
#print axioms three_open
#print axioms through_six
#print axioms examples

end ConsecutiveTriples
