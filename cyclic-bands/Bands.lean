import Std
/-! Finite checks for two posets. A set is a mask, in three bytes from low
to high: a, b, c. Positions within a byte are numbered from 0. -/
namespace Bands

def rot (x : Nat) := ((x <<< 1) &&& 255) ||| (x >>> 7)
def prev (x : Nat) := (x >>> 1) ||| ((x &&& 1) <<< 7)
def touch (x : Nat) := x ||| rot x ||| prev x

def up (s : Nat) : Nat :=
  let a := s &&& 255
  let b := (s >>> 8) &&& 255
  ((a ||| rot a) <<< 8) ||| ((touch a ||| b ||| prev b) <<< 16)
def down (s : Nat) : Nat :=
  let b := (s >>> 8) &&& 255
  let c := s >>> 16
  (touch c ||| b ||| prev b) ||| ((c ||| rot c) <<< 8)

def ring : Nat := (1 <<< 24) - 1
-- Delete a4,a7,a8,b8,c3,c7,c8. No wraparound comparisons remain.
def strip : Nat := 55 ||| (127 <<< 8) ||| (59 <<< 16)

def antichains (p : Nat) : Array Nat := Id.run do
  -- A column is a chain. Pick none, a, b, or c in each.
  let mut v := #[0]
  for i in [:8] do
    let old := v
    for j in [:3] do
      let w := 1 <<< (i + 8*j)
      if w &&& p != 0 then
        let incompatible := up w ||| down w
        for s in old do
          if s &&& incompatible == 0 then v := v.push (s ||| w)
  return v

def vertices (p : Nat) (ideals : Bool) : Array Nat :=
  let v := antichains p
  if ideals then v.map (fun s => s ||| (p &&& down s)) else v

def neighborhoods (shift : Nat) : Array Nat :=
  (Array.range 256).map fun x => up (x <<< shift) ||| down (x <<< shift)

def na := neighborhoods 0
def nb := neighborhoods 8
def nc := neighborhoods 16

-- Breadth-first flood fill in an induced comparability graph.
def connected (s : Nat) : Bool := Id.run do
  if s == 0 then return false
  let mut reached := s ^^^ (s &&& (s-1))
  for _ in [:24] do
    if reached == s then return true
    let nbr := na[reached &&& 255]! ||| nb[(reached >>> 8) &&& 255]! ||| nc[reached >>> 16]!
    let next := reached ||| (s &&& nbr)
    if next == reached then return false
    reached := next
  return reached == s

def graph (v : Array Nat) (ideals : Bool) : Array (Array Nat) := Id.run do
  let mut g := Array.replicate v.size #[]
  for i in [:v.size] do
    let x := v[i]!
    let mut row := #[]
    for j in [:i] do
      let y := v[j]!
      if !ideals || (x &&& y == x) || (x &&& y == y) then
        if connected (x ^^^ y) then
          row := row.push j
          g := g.modify j (fun a => a.push i)
    g := g.set! i row
  return g

-- In balls[i], bit j indicates that vertex j is reachable from i within
-- the current radius. One round unions the previous closed neighbor balls.
def diameterIs (g : Array (Array Nat)) (d : Nat) : Bool := Id.run do
  let full := (1 <<< g.size) - 1
  let mut balls := (Array.range g.size).map fun i => 1 <<< i
  for r in [:d+1] do
    if balls.all (· == full) then return r == d
    let mut next := #[]
    for i in [:g.size] do
      let mut b := balls[i]!
      for j in g[i]! do
        b := b ||| balls[j]!
        if b == full then break
      next := next.push b
    balls := next
  return false

def check (p : Nat) (ideals : Bool) (nv ne d : Nat) : Bool :=
  let v := vertices p ideals
  let g := graph v ideals
  connected p && v.size == nv && g.foldl (fun z a => z + a.size) 0 == 2*ne && diameterIs g d

theorem strip_order : check strip true 972 13698 7 = true := by native_decide
theorem strip_chain : check strip false 972 13698 5 = true := by native_decide
theorem ring_order : check ring true 6562 368153 8 = true := by native_decide
theorem ring_chain : check ring false 6562 368153 5 = true := by native_decide

#print axioms strip_order
#print axioms strip_chain
#print axioms ring_order
#print axioms ring_chain
end Bands
