import Std

/- Finite enumeration of free L packings. Each bit of a natural number
   records one cell of the square, in row-major order. -/
namespace LClumsyPacking

def spin (n : Nat) (p : Nat × Nat) : Nat × Nat := (n - 1 - p.2, p.1)

-- (x,y) is the top left of the unrotated bounding box. Vary it over
-- every legal translation and rotate the entire square four ways.
def masks (a b : Nat) : List Nat := Id.run do
  let w := a
  let n := w + b + 1
  let mut out := []
  for x in List.range (b + 1) do
    for y in List.range (w + 1) do
      let mut t := ((List.range (w + 1)).map fun i => (x + i, y)) ++
                   ((List.range b).map fun j => (x, y + j + 1))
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

-- Two conjectures following Theorem 3.11 in Miller, O’Connor and Shank.
theorem L36 : answer 3 6 3 = true := by native_decide
theorem L27 : answer 2 7 4 = true := by native_decide

#print axioms L36
#print axioms L27

/- Universal arithmetic part of the proof. Each row below gives the
   parameters of one symbolic calculation in verify.py. The two coverage
   theorems supply witnesses for all the calculations needed at a given
   board size. The geometric contradictions are checked in Python. -/

def offset (a : Nat) : Nat := if a = 1 then 1 else 0

def claim (a b : Nat) : Nat :=
  if b ≤ a + 1 + offset a then 2 else if b ≤ 2 * a + 2 + offset a then 3 else 4

def upperRow (a b k u v : Nat) : Prop :=
  match k with
  | 2 => (a = 1 + u ∧ b = a) ∨ (a = 1 + u ∧ b = a + 1) ∨
         (a = 1 ∧ b = 3)
  | 3 => (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5) ∨
         (a = 2 + u + v ∧ b = 4 + 2 * u + v) ∨
         (a = 2 + u + v ∧ b = 5 + 2 * u + v) ∨
         (a = 2 + u ∧ b = 2 * a + 2)
  | 4 => (a = 2 + u ∧ b = 2 * a + 3 + v) ∨ (a = 1 ∧ b = 6 + u)
  | _ => False

def lowerRow (a b k u v : Nat) : Prop :=
  match k with
  | 1 => a = 1 + u ∧ b = 1 + u + v
  | 2 => (a = 2 + u ∧ b = 4 + u + v) ∨ (a = 1 ∧ b = 4 + v)
  | 3 => (a = 2 + u ∧ b = 7 + 2 * u + v) ∨ (a = 1 ∧ b = 6 + v)
  | _ => False

theorem offsetCases (a : Nat) (ha : 1 ≤ a) :
    (offset a = 0 ∧ 2 ≤ a) ∨ (offset a = 1 ∧ a = 1) := by
  unfold offset
  split <;> omega

theorem upperCoverage (a b : Nat) (ha : 1 ≤ a) (hb : a ≤ b) :
    ∃ u v, upperRow a b (claim a b) u v := by
  have e := offsetCases a ha
  unfold claim
  split
  · exact ⟨a - 1, 0, by unfold upperRow; omega⟩
  split
  · by_cases h : b ≤ 2 * a
    · exact ⟨b - a - 2, 2 * a - b, by unfold upperRow; omega⟩
    exact ⟨a - 2, 0, by unfold upperRow; omega⟩
  by_cases h : a = 1
  · exact ⟨b - 6, 0, by unfold upperRow; omega⟩
  exact ⟨a - 2, b - (2 * a + 3), by unfold upperRow; omega⟩

theorem lowerCoverage (a b k : Nat) (ha : 1 ≤ a) (hb : a ≤ b)
    (hk : 1 ≤ k) (hlt : k < claim a b) : ∃ u v, lowerRow a b k u v := by
  have e := offsetCases a ha
  have bounds : k ≤ 3 ∧ (k ≥ 2 → b > a + 1 + offset a) ∧
      (k ≥ 3 → b > 2 * a + 2 + offset a) := by
    unfold claim at hlt
    repeat' first | split at hlt | omega
  have h : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl
  · exact ⟨a - 1, b - a, by unfold lowerRow; omega⟩
  · by_cases ha' : a = 1
    · exact ⟨0, b - 4, by unfold lowerRow; omega⟩
    exact ⟨a - 2, b - a - 2, by unfold lowerRow; omega⟩
  by_cases ha' : a = 1
  · exact ⟨0, b - 6, by unfold lowerRow; omega⟩
  exact ⟨a - 2, b - (2 * a + 3), by unfold lowerRow; omega⟩

#print axioms upperCoverage
#print axioms lowerCoverage

end LClumsyPacking
