import Std
-- Unbounded costs. none denotes an impossible state.
def states : List (Nat × Nat) := [(0,0),(0,1),(1,0),(1,1),(1,2),(2,1),(2,2)]
def trans (ind : Bool) (k : Nat) (s : Nat × Nat) (mask : Nat) :=
  let old := [s.1,s.2,0,0,0,0]
  let q := (List.range 6).map fun i => if i<2 then decide (old[i]! = 2) else mask.testBit (i-2)
  let ds := (List.range 6).map fun i =>
    if q[i]! then 2 else if q[(i+5)%6]! || q[(i+1)%6]! || old[i]! == 1 then 1 else 0
  let ok := (List.range 6).all fun i =>
    (!(ind && q[i]! && q[(i+1)%6]!)) && (i == k || i == k+1 || ds[i]! != 0)
  ((ds[k+1]!,ds[k]!), if ok then some ((q.drop 2).filter id).length else none)
abbrev Cost := Option Nat
abbrev Row := List Cost
def bump (z : Nat) (c : Cost) : Cost := c.map (· + z)
def liftRow (z : Nat) (v : Row) := v.map (bump z)
def best : Cost → Cost → Cost
| none, d => d
| c, none => c
| some a, some b => some (min a b)
def least (v : Row) := v.foldr best none

theorem least_shift (z : Nat) (v : Row) :
    least (liftRow z v) = bump z (least v) := by
  have h : ∀ c d, best (bump z c) (bump z d) = bump z (best c d) := by
    intro c d
    cases c <;> cases d <;> simp [best, bump] <;> omega
  induction v with
  | nil => rfl
  | cons c v ih =>
    change best (bump z c) (least (liftRow z v)) = bump z (best c (least v))
    rw [ih,h]

-- Each arc consists of an input row index and a finite added cost.
def arcs (ind : Bool) (k : Nat) (t : Nat × Nat) : List (Nat × Nat) :=
  (List.range states.length).flatMap fun i =>
    (List.range 16).filterMap fun mask =>
      let p := trans ind k states[i]! mask
      if p.1 == t then p.2.map (i, ·) else none
def price (v : Row) (e : Nat × Nat) := bump e.2 (v[e.1]?).join
def step (ind : Bool) (v : Row) (k : Nat) : Row :=
  states.map fun t => least ((arcs ind k t).map (price v))

theorem price_shift (z : Nat) (v : Row) (e : Nat × Nat) :
    price (liftRow z v) e = bump z (price v e) := by
  simp only [price, liftRow, List.getElem?_map]
  cases v[e.1]? with
  | none => rfl
  | some x => cases x <;> simp [bump] <;> omega

theorem step_shift (ind : Bool) (z : Nat) (v : Row) (k : Nat) :
    step ind (liftRow z v) k = liftRow z (step ind v k) := by
  unfold step
  simp only [liftRow, List.map_map]
  apply List.map_congr_left
  intro t _
  exact (congrArg least (show (arcs ind k t).map (price (liftRow z v)) =
    liftRow z ((arcs ind k t).map (price v)) from by
      simp only [liftRow, List.map_map]
      apply List.map_congr_left
      intro e _
      exact price_shift z v e)).trans (least_shift z _)

def run (ind : Bool) (w : List Nat) := (3::w).foldl (step ind)
  [some 0,none,none,none,some 1,some 1,if ind then none else some 2]
def finish (ind : Bool) (w : List Nat) := least ((step ind (run ind w) 3).drop 3)
def word : List Nat := [2,3,2,3,3,4,2,4,4]
def check : Bool := Id.run do
  let w := word
  let ws := [w,w++w,w++w++w]
  return ws.map (run false) == [[12,12,13,13,13,13,14],[23,23,23,23,23,23,24],[33,33,34,34,34,34,35]].map (List.map some) &&
    ws.map (run true) == [13,24,35].map (fun n => List.replicate 6 (some n) ++ [none]) &&
    ws.map (finish false) == [14,24,35].map some && ws.map (finish true) == [14,25,36].map some &&
    finish false (w.take 7) == some 11 && finish true (w.take 7) == some 12 &&
    (List.range 9).all (fun i =>
      let t := ((w++w).drop i).take 6
      finish false t == some 10 && finish true t == some 10)
theorem table : check = true := by native_decide
#print axioms table

theorem list_shift (ind : Bool) (z : Nat) (v : Row) (ks : List Nat) :
    ks.foldl (step ind) (liftRow z v) = liftRow z (ks.foldl (step ind) v) := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, step_shift, ih, List.foldl_cons]

def blocks : Nat → List Nat
| 0 => []
| n+1 => blocks n ++ (word ++ word)
def inc (ind : Bool) := if ind then 22 else 21
theorem baseShift (ind : Bool) : run ind (blocks 2) =
    liftRow (inc ind) (run ind (blocks 1)) := by
  cases ind <;> native_decide
theorem baseValue (ind : Bool) : finish ind (blocks 1) = some (inc ind + 3) := by
  cases ind <;> native_decide

theorem afterBlocks (ind : Bool) (n : Nat) :
    run ind (blocks (n+1)) = (word ++ word).foldl (step ind) (run ind (blocks n)) := by
  unfold run
  rw [blocks, ← List.cons_append, List.foldl_append]

theorem periodic (ind : Bool) (r : Nat) :
    run ind (blocks (r+2)) = liftRow (inc ind) (run ind (blocks (r+1))) := by
  induction r with
  | zero => exact baseShift ind
  | succ r ih =>
    rw [afterBlocks ind (r+2), ih, list_shift, ← afterBlocks]
    exact congrArg (liftRow (inc ind)) ih

theorem value (ind : Bool) (r : Nat) :
    finish ind (blocks (r+1)) = some (inc ind * (r+1) + 3) := by
  induction r with
  | zero => simpa using baseValue ind
  | succ r ih =>
    have aux : finish ind (blocks (r+2)) = bump (inc ind) (finish ind (blocks (r+1))) := by
      unfold finish
      rw [periodic, step_shift, liftRow, ← List.map_drop]
      exact least_shift _ _
    rw [aux, ih]
    simp only [bump, Option.map_some, Option.some.injEq, Nat.mul_succ]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
theorem gap (r : Nat) (h : 1 ≤ r) :
    finish false (blocks r) = some (21*r+3) ∧ finish true (blocks r) = some (22*r+3) := by
  cases r with
  | zero => omega
  | succ n => exact ⟨value false n, value true n⟩
#print axioms gap
