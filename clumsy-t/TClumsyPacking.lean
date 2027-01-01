import Std

/- Finite enumeration of free T packings. Each bit of a natural number
   records one cell of the square, in row-major order. -/
namespace TClumsyPacking

def spin (n : Nat) (p : Nat × Nat) : Nat × Nat := (n - 1 - p.2, p.1)

-- (x,y) is the top left of the unrotated bounding box. Vary it over
-- every legal translation and rotate the entire square four ways.
def masks (a b : Nat) : List Nat := Id.run do
  let w := 2 * a
  let n := w + b + 1
  let mut out := []
  for x in List.range (b + 1) do
    for y in List.range (w + 1) do
      let mut t := ((List.range (w + 1)).map fun i => (x + i, y)) ++
                   ((List.range b).map fun j => (x + a, y + j + 1))
      for _ in List.range 4 do
        let s := t.foldl (fun v p => v ||| (1 <<< (n * p.2 + p.1))) (0 : Nat)
        out := s :: out
        t := t.map (spin n)
  return out

-- Can the packing be made maximal with at most k further tiles?
-- A maximal extension has to hit the first available tile p. Try every
-- tile t meeting p, retaining precisely the tiles disjoint from t.
def possible : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k + 1, p :: ps => (p :: ps).any fun t =>
      (p &&& t != 0) && possible k ((p :: ps).filter fun u => u &&& t == 0)

def answer (a b k : Nat) : Bool :=
  let P := masks a b
  possible k P && !(possible (k - 1) P)

-- The gap between the two intervals, then short and long stems.
theorem T25 : answer 2 5 2 = true := by native_decide
theorem T26 : answer 2 6 3 = true := by native_decide
theorem T27 : answer 2 7 2 = true := by native_decide
theorem T41 : answer 4 1 4 = true := by native_decide
theorem T19 : answer 1 9 4 = true := by native_decide

#print axioms T25
#print axioms T26
#print axioms T27
#print axioms T41
#print axioms T19

/- Universal arithmetic part of the proof. Each row below gives the
   parameters of one symbolic calculation in verify.py. The two coverage
   theorems supply witnesses for all the calculations needed at a given
   board size. The geometric contradictions are checked in Python. -/

def claim (a b : Nat) : Nat :=
  if (3 * b + 1 ≥ 2 * a ∧ b ≤ 2 * a + 1) ∨ (3 * a + 1 ≤ b ∧ b ≤ 4 * a + 1)
  then 2
  else if 2 * b + 1 ≥ a ∧ b ≤ 6 * a + 2 then 3 else 4

def upperRow (a b k u v : Nat) : Prop :=
  match k with
  | 2 => (a = 2 + 3 * u + v ∧ b = 1 + 2 * u + v) ∨
         (a = 1 + u + v ∧ b = 1 + 2 * u + v) ∨
         (a = 1 + u ∧ b = 2 * a) ∨
         (a = 1 + u ∧ b = 2 * a + 1) ∨
         (a = 1 + u + v ∧ b = 4 + 4 * u + 3 * v) ∨
         (a = 1 + u + v ∧ b = 5 + 4 * u + 3 * v)
  | 3 => (a = 3 + 3 * u + 2 * v ∧ b = 1 + 2 * u + v) ∨
         (a = 4 + 3 * u + 2 * v ∧ b = 2 + 2 * u + v) ∨
         (a = 2 + u + v ∧ b = 6 + 3 * u + 2 * v) ∨
         (a = 1 + u + v ∧ b = 6 + 5 * u + 4 * v) ∨
         (a = 1 + u + v ∧ b = 7 + 5 * u + 4 * v) ∨
         (a = 1 + u + v ∧ b = 7 + 6 * u + 5 * v) ∨
         (a = 1 + u + v ∧ b = 8 + 6 * u + 5 * v)
  | 4 => (a = 4 + 2 * u + v ∧ b = 1 + u) ∨
         (a = 1 + u ∧ b = 9 + 6 * u + v)
  | _ => False

def lowerRow (a b k u v : Nat) : Prop :=
  match k with
  | 1 => a = 1 + u ∧ b = 1 + v
  | 2 => (a = 3 + 3 * u + v ∧ b = 1 + 2 * u) ∨
         (a = 4 + 3 * u + v ∧ b = 2 + 2 * u) ∨
         (a = 2 + u + v ∧ b = 6 + 3 * u + 2 * v) ∨
         (a = 1 + u ∧ b = 6 + 4 * u + v)
  | 3 => (a = 4 + 2 * u + v ∧ b = 1 + u) ∨
         (a = 1 + u ∧ b = 9 + 6 * u + v)
  | _ => False

theorem upperCoverage (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ u v, upperRow a b (claim a b) u v := by
  unfold claim
  split
  · by_cases h : b < a
    · exact ⟨a - b - 1, 3 * b + 1 - 2 * a, .inl ⟨by omega, by omega⟩⟩
    by_cases h' : b < 2 * a
    · exact ⟨b - a, 2 * a - b - 1, .inr (.inl ⟨by omega, by omega⟩)⟩
    by_cases h'' : 3 * a + 1 ≤ b ∧ b ≤ 4 * a
    · exact ⟨b - 3 * a - 1, 4 * a - b, .inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))⟩
    by_cases eq : b = 2 * a
    · exact ⟨a - 1, 0, .inr (.inr (.inl ⟨by omega, by omega⟩))⟩
    by_cases successor : b = 2 * a + 1
    · exact ⟨a - 1, 0, .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))⟩
    exact ⟨a - 1, 0, .inr (.inr (.inr (.inr (.inr (⟨by omega, by omega⟩)))))⟩
  split
  · by_cases h : b < a
    · by_cases h' : 3 * b + 3 ≤ 2 * a
      · exact ⟨2 * b + 1 - a, 2 * a - 3 * b - 3, .inl ⟨by omega, by omega⟩⟩
      exact ⟨a - b - 2, 0, .inr (.inl ⟨by omega, by omega⟩)⟩
    by_cases h' : b ≤ 3 * a
    · exact ⟨b - 2 * a - 2, 3 * a - b, .inr (.inr (.inl ⟨by omega, by omega⟩))⟩
    by_cases h'' : b ≤ 5 * a + 1
    · exact ⟨b - 4 * a - 2, 5 * a + 1 - b, .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))⟩
    by_cases h''' : b ≤ 6 * a + 1
    · exact ⟨b - 5 * a - 2, 6 * a + 1 - b, .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))))⟩
    exact ⟨a - 1, 0, .inr (.inr (.inr (.inr (.inr (.inr (⟨by omega, by omega⟩))))))⟩
  by_cases h : b < a
  · exact ⟨b - 1, a - 2 * b - 2, .inl ⟨by omega, by omega⟩⟩
  exact ⟨a - 1, b - 6 * a - 3, .inr (⟨by omega, by omega⟩)⟩

theorem lowerCoverage (a b k : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hlt : k < claim a b) : ∃ u v, lowerRow a b k u v := by
  have bounds : k ≤ 3 ∧
      (k ≥ 2 → 3 * b + 2 ≤ 2 * a ∨ (2 * a + 2 ≤ b ∧ b ≤ 3 * a) ∨ 4 * a + 2 ≤ b) ∧
      (k ≥ 3 → 2 * b + 2 ≤ a ∨ 6 * a + 3 ≤ b) := by
    unfold claim at hlt
    repeat' first | split at hlt | omega
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl
  · exact ⟨a - 1, b - 1, ⟨by omega, by omega⟩⟩
  · by_cases h' : 3 * b + 2 ≤ 2 * a
    · by_cases odd : b % 2 = 1
      · exact ⟨b / 2, a - 3 - 3 * (b / 2), .inl ⟨by omega, by omega⟩⟩
      exact ⟨b / 2 - 1, a - 1 - 3 * (b / 2), .inr (.inl ⟨by omega, by omega⟩)⟩
    by_cases h'' : b ≤ 3 * a
    · exact ⟨b - 2 * a - 2, 3 * a - b, .inr (.inr (.inl ⟨by omega, by omega⟩))⟩
    exact ⟨a - 1, b - 4 * a - 2, .inr (.inr (.inr (⟨by omega, by omega⟩)))⟩
  by_cases h' : b < a
  · exact ⟨b - 1, a - 2 * b - 2, .inl ⟨by omega, by omega⟩⟩
  exact ⟨a - 1, b - 6 * a - 3, .inr (⟨by omega, by omega⟩)⟩

#print axioms upperCoverage
#print axioms lowerCoverage

end TClumsyPacking
