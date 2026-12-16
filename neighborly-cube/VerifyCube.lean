import Std

/-!
Exact finite certificate for four simplicial 0/1-polytopes.
With Lean 4.19.0, run in the directory containing all three sources

    lean "$PWD/VerifyCube.lean"

CubeData.lean and ExtraData.lean are read as plain text. Neither must be compiled.

The theorems below check integer arithmetic and incidences via native_decide.
The argument using the connectedness of the facet graph is separate.
-/
namespace CubeCheck

/-- Read only integer rows from the generated files, avoiding the cost
    of elaborating thousands of literals. All rows are untrusted. -/
def loadRows (text : String) : Array (Nat × Array Int) := Id.run do
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.trim.startsWith "(" then
      let [m, v] := (line.trim.drop 1).splitOn ", #[" | return #[]
      let some mask := m.toNat? | return #[]
      let some row := ((v.takeWhile (· != ']')).splitOn ", ").mapM String.toInt? | return #[]
      out := out.push (mask, row.toArray)
  return out

def blocks := (include_str "CubeData.lean").splitOn "def cert"
def cert10 := loadRows (include_str "ExtraData.lean")
def cert12 := loadRows (blocks[1]?.getD "")
def cert13 := loadRows (blocks[2]?.getD "")

def cert15 := loadRows (blocks[3]?.getD "")

def vs10 : Array Nat :=
  #[250,469,907,822,621,167,334,668,313,595,483,966,940,888,753,42,84,137,274,517]

/-- Left rotation of a d-bit word. Coordinate zero is the high bit. -/
def rotate (d x : Nat) : Nat :=
  (2*x) % (2^d) + x / (2^(d-1))

def vertices (d a b : Nat) : Array Nat := Id.run do
  let mut vs := #[]
  for seed in [a, b] do
    let mut x := seed
    for _ in [:d] do
      vs := vs.push x
      x := rotate d x
  return vs

/-- Evaluate a rotated inequality on every vertex. Return exactly the indices
    of equality as a bit mask, or fail on a violation or the wrong count. -/
def support (d : Nat) (vs : Array Nat) (row : Array Int) (k : Nat) :
    Option Nat := Id.run do
  if row.size != d + 1 then return none
  let mut mask := 0
  let mut count := 0
  for i in [:vs.size] do
    let x := vs[i]!
    let mut lhs : Int := 0
    for j in [:d] do
      if x.testBit (d - 1 - j) then lhs := lhs + row[(j+k)%d]!
    if lhs > row[d]! then return none
    if lhs == row[d]! then
      mask := mask + 2^i
      count := count + 1
  if count != d then return none
  return some mask

/-- Check the words, all support inequalities, pair coverage, and
    two distinct facets at every one-vertex deletion. -/
def check (d : Nat) (vs : Array Nat) (shifts nFacets nRidges : Nat)
    (cert : Array (Nat × Array Int)) : Bool := Id.run do
  let n := 2*d
  if vs.size != n then return false
  for i in [:n] do
    if vs[i]! >= 2^d then return false
    for j in [:i] do
      if vs[i]! == vs[j]! || vs[i]! + vs[j]! == 2^d - 1 then return false

  -- In sign coordinates the sum of all vertices is zero.
  for j in [:d] do
    let mut weight := 0
    for v in vs do
      if v.testBit j then weight := weight + 1
    if weight != d then return false

  let mut facets : Std.HashSet Nat := {}
  for (expected, row) in cert do
    for k in [:shifts] do
      let some mask := support d vs row k | return false
      if k == 0 && mask != expected then return false
      facets := facets.insert mask
  if facets.size != nFacets then return false

  let mut ridges : Std.HashMap Nat Nat := {}
  let mut covered := Array.replicate n (0 : Nat)
  for f in facets.toArray do
    for i in [:n] do
      if f.testBit i then
        let r := f - 2^i
        ridges := ridges.insert r (ridges.getD r 0 + 1)
        covered := covered.modify i (fun s => s ||| f)
  if ridges.size != nRidges then return false
  for (_, visits) in ridges.toArray do
    if visits != 2 then return false
  return covered.all (fun mask => mask == 2^n - 1)

theorem certificate10 :
    check 10 vs10 1 1119 5595 cert10 = true := by
  native_decide

theorem certificate12 :
    check 12 (vertices 12 0b000010011101 0b111111001000) 12 4576 27456 cert12 = true := by
  native_decide

theorem certificate13 :
    check 13 (vertices 13 0b0000010100111 0b1111110100100) 13 10064 65416 cert13 = true := by
  native_decide

theorem certificate15 :
    check 15 (vertices 15 0b000101100101001 0b111101110000110) 15 42428 318210 cert15 = true := by
  native_decide

#print axioms certificate10
#print axioms certificate12
#print axioms certificate13
#print axioms certificate15

end CubeCheck
