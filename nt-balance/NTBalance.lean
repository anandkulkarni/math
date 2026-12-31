import Std

/-!
A hypercube test for ultra NT-balance. Lean 4.19.0, standard library only.

A network stores a finite enumeration and candidate distances. Its edges are
exactly the pairs at distance one. Validity certifies these labels by local
conditions. Theorem Valid.shortest proves the ordinary walk interpretation.
All the counts include both endpoints. The last section checks the 24-vertex
example also found by Luke Michael Ayre (LuminaBench, 2 December 2026).
-/

namespace NTBalance

def total {α : Type} (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: ys => f x + total ys f

theorem total_congr {α : Type} (xs : List α) (f g : α → Int) (h : ∀ x, f x = g x) :
    total xs f = total xs g := by rw [funext h]

theorem total_add {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; omega

theorem total_sub {α : Type} (xs : List α) (f g : α → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; omega

theorem total_zero {α : Type} (xs : List α) :
    total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [total]

structure Network where
  V : Type
  xs : List V
  d : V → V → Nat

namespace Network

variable {G : Network}

def Adj (G : Network) (u v : G.V) : Prop := G.d u v = 1

/-- Since distances vanish only on the diagonal, 'once' says that the
enumeration includes every vertex exactly once. -/
structure Valid (G : Network) : Prop where
  zero : ∀ x y, G.d x y = 0 ↔ x = y
  symm : ∀ x y, G.d x y = G.d y x
  once : ∀ u, total G.xs (fun x => if G.d x u = 0 then 1 else 0) = 1
  step : ∀ x u v, G.Adj u v → G.d x v ≤ G.d x u + 1
  down : ∀ x v, 0 < G.d x v → ∃ u, G.Adj u v ∧ G.d x v = G.d x u + 1

inductive Walk (G : Network) (x : G.V) : G.V → Nat → Prop
  | here : Walk G x x 0
  | step {u v k} : Walk G x u k → G.Adj u v → Walk G x v (k+1)

theorem Valid.shortest (h : G.Valid) (x v : G.V) :
    G.Walk x v (G.d x v) ∧ ∀ k, G.Walk x v k → G.d x v ≤ k := by
  constructor
  · suffices ∀ k y, G.d x y = k → G.Walk x y k from this _ v rfl
    intro k
    induction k with
    | zero => intro y e; rw [← (h.zero x y).mp e]; exact .here
    | succ k ih =>
      intro y e
      obtain ⟨u, hu, hd⟩ := h.down x y (by omega)
      exact .step (ih u (by omega)) hu
  · intro k w
    induction w with
    | here => exact Nat.le_of_eq ((h.zero x x).mpr rfl)
    | step w e ih => exact Nat.le_trans (h.step _ _ _ e) (Nat.succ_le_succ ih)

def within (G : Network) (D : Nat) : Prop := ∀ x y, G.d x y ≤ D

/-- Tang's strict integer threshold, in the order n_a(u,v). -/
def count (G : Network) (u v : G.V) (a : Int) : Nat :=
  G.xs.countP (fun x => decide ((G.d x u : Int) < a + (G.d x v : Int)))

def NT (G : Network) : Prop := ∀ u v, G.count u v 0 = G.count v u 0
def Ultra (G : Network) : Prop := ∀ u v a, G.count u v a = G.count v u a

def side (i j t : Nat) : Int := if i + t < j then 1 else 0
def wins (G : Network) (u v : G.V) (t : Nat) : Int :=
  total G.xs (fun x => side (G.d x u) (G.d x v) t)
def b (G : Network) (u v : G.V) (t : Nat) : Int :=
  G.wins u v t - G.wins v u t
def Through (G : Network) (m : Nat) : Prop := ∀ u v t, t ≤ m → G.b u v t = 0

theorem wins_count (u v : G.V) (t : Nat) :
    G.wins u v t = (G.count u v (-(t : Int)) : Int) := by
  unfold wins count
  induction G.xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, ih, List.countP_cons, decide_eq_true_eq]
    simp only [side]
    split <;> split <;> omega

theorem complement (u v : G.V) (t : Nat) :
    (G.count u v ((t : Int)+1) : Int) + G.wins v u t = G.xs.length := by
  unfold wins count
  induction G.xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.countP_cons, decide_eq_true_eq, List.length_cons]
    simp only [side] at ih ⊢
    split <;> split <;> omega

theorem nt_iff : G.NT ↔ G.Through 0 := by
  simp [NT, Through, b, wins_count, Int.sub_eq_zero, Int.ofNat_inj]

theorem ultra_iff : G.Ultra ↔ ∀ u v t, G.b u v t = 0 := by
  constructor
  · intro h u v t
    unfold b
    rw [wins_count, wins_count, h u v]; simp
  · intro h u v a
    by_cases ha : a ≤ 0
    · have e := h u v (-a).toNat
      unfold b at e
      rw [wins_count, wins_count, show -(((-a).toNat : Nat) : Int) = a by omega] at e
      omega
    · let t := (a - 1).toNat
      have ht : (t : Int) + 1 = a := by dsimp [t]; omega
      have e := h u v t
      have h₁ := complement (G := G) u v t
      have h₂ := complement (G := G) v u t
      rw [ht] at h₁ h₂
      unfold b at e
      omega

/-- Cartesian product with a single edge. -/
def prism (G : Network) : Network where
  V := G.V × Bool
  xs := G.xs.flatMap fun x => [(x,false), (x,true)]
  d := fun x y => G.d x.1 y.1 + if x.2 = y.2 then 0 else 1

theorem total_prism (G : Network) (f : G.V × Bool → Int) :
    total G.prism.xs f = total G.xs (fun x => f (x,false)) +
      total G.xs (fun x => f (x,true)) := by
  change total (G.xs.flatMap fun x => [(x,false), (x,true)]) f = _
  induction G.xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, total, ih]
    omega

theorem prism_edges (h : G.Valid) (u v : G.V) (i j : Bool) :
    G.prism.Adj (u,i) (v,j) ↔ (G.Adj u v ∧ i = j) ∨ (u = v ∧ i ≠ j) := by
  by_cases e : i = j <;> simp [Adj, prism, e, h.zero]

theorem Valid.prism_valid (h : G.Valid) : G.prism.Valid := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩
    by_cases e : i = j <;> simp [prism, e, h.zero]
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp only [prism, h.symm x y, eq_comm (a := i)]
  · rintro ⟨u,i⟩
    rw [total_prism]
    cases i <;> simp [prism, h.once, total_zero]
  · rintro ⟨x,k⟩ ⟨u,i⟩ ⟨v,j⟩ e
    rcases (prism_edges h u v i j).mp e with ⟨ha,rfl⟩ | ⟨rfl,_⟩
    · have := h.step x u v ha
      simp only [prism]; omega
    · simp only [prism]; split <;> split <;> omega
  · rintro ⟨x,i⟩ ⟨v,j⟩ hpos
    by_cases e : i = j
    · subst j
      simp [prism] at hpos
      obtain ⟨u, ha, hd⟩ := h.down x v hpos
      exact ⟨(u,i), (prism_edges h u v i i).mpr (.inl ⟨ha,rfl⟩), by simpa [prism]⟩
    · exact ⟨(v,i), (prism_edges h v v i j).mpr (.inr ⟨rfl,e⟩), by simp [prism, e]⟩

/-- Signed contribution of one vertex at a nonnegative margin t. -/
def vote (i j t : Nat) := side i j t - side j i t

theorem b_total (u v : G.V) (t : Nat) :
    G.b u v t = total G.xs (fun x => vote (G.d x u) (G.d x v) t) := by
  unfold b wins vote
  rw [total_sub]

private theorem same_vote (i j t : Nat) : vote (i+1) (j+1) t = vote i j t := by
  simp only [vote, side]; repeat' first | omega | split

private theorem shift_vote (i j t : Nat) :
    vote i (j+1) t + vote (i+1) j t = vote i j (t-1) + vote i j (t+1) := by
  cases t <;> simp only [vote, side] <;> (repeat' first | omega | split)

theorem same (u v : G.V) (i : Bool) (t : Nat) :
    G.prism.b (u,i) (v,i) t = G.b u v t + G.b u v t := by
  rw [b_total, total_prism, b_total]
  cases i <;> simp [prism, same_vote]

theorem opposite (u v : G.V) (i : Bool) (t : Nat) :
    G.prism.b (u,i) (v,!i) t = G.b u v (t-1) + G.b u v (t+1) := by
  rw [b_total, total_prism, b_total, b_total, ← total_add, ← total_add]
  apply total_congr
  intro x
  cases i <;> simp [prism, shift_vote, Int.add_comm (vote (_+1) _ _) (vote _ (_+1) _)]

theorem through_prism (m : Nat) : G.prism.Through m ↔ G.Through (m+1) := by
  constructor
  · intro h u v
    have low (t : Nat) (ht : t ≤ m) : G.b u v t = 0 := by
      have e := h (u,false) (v,false) t ht
      rw [same] at e
      omega
    intro t ht
    by_cases e : t ≤ m
    · exact low t e
    · have s := h (u,false) (v,!false) m (Nat.le_refl _)
      rw [opposite, low (m-1) (by omega), Int.zero_add] at s
      rwa [show t = m+1 by omega]
  · rintro h ⟨u,i⟩ ⟨v,j⟩ t ht
    by_cases e : j = i
    · subst j; rw [same, h u v t (by omega)]; rfl
    · have ej : j = !i := by cases i <;> cases j <;> simp_all
      subst j
      rw [opposite, h u v (t-1) (by omega), h u v (t+1) (by omega)]
      rfl

/-- Iterating the verified prism construction forms the product with Q_m. -/
def cube (G : Network) : Nat → Network
  | 0 => G
  | m+1 => (G.cube m).prism

theorem Valid.cube_valid (h : G.Valid) (m : Nat) : (G.cube m).Valid := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ih.prism_valid

theorem through_cube (G : Network) (m n : Nat) :
    (G.cube m).Through n ↔ G.Through (n+m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [cube, through_prism, ih, show n+1+m = n+(m+1) by omega]

theorem cube_test (G : Network) (m : Nat) : (G.cube m).NT ↔ G.Through m := by
  rw [nt_iff, through_cube, Nat.zero_add]

/-! The one remaining margin is forced by constant transmission. -/

def trans (G : Network) (u : G.V) : Int := total G.xs (fun x => G.d x u)

theorem transmission (h : G.Valid) (hn : G.NT) (u v : G.V) :
    G.trans v = G.trans u := by
  have he (p q : G.V) (e : G.Adj p q) : G.trans q = G.trans p := by
    have hb := nt_iff.mp hn p q 0 (Nat.le_refl 0)
    rw [b_total] at hb
    have eq (x : G.V) : vote (G.d x p) (G.d x q) 0 =
        (G.d x q : Int) - (G.d x p : Int) := by
      have h₁ := h.step x p q e
      have h₂ := h.step x q p (by unfold Adj; rw [h.symm]; exact e)
      unfold vote side
      split <;> split <;> omega
    rw [total_congr _ _ _ eq, total_sub] at hb
    exact Int.sub_eq_zero.mp hb
  have along (k : Nat) (w : G.Walk u v k) : G.trans v = G.trans u := by
    induction w with
    | here => rfl
    | step _ e ih => exact (he _ _ e).trans ih
  exact along _ (h.shortest u v).1

def partialSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => partialSum f n + f n

theorem sum_zero {f : Nat → Int} {m : Nat} (h : ∀ t, t < m → f t = 0) :
    partialSum f m = 0 := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [partialSum, ih (fun t ht => h t (by omega)), h n (by omega)]; rfl

theorem sum_total {α : Type} (xs : List α) (f : α → Nat → Int) (m : Nat) :
    partialSum (fun t => total xs (fun x => f x t)) m =
    total xs (fun x => partialSum (f x) m) := by
  induction m with
  | zero => simp [partialSum, total_zero]
  | succ n ih =>
    simp only [partialSum, ih]
    rw [total_add]

theorem sum_vote (i j m : Nat) :
    partialSum (vote i j) m = (min m (j-i) : Nat) - ((min m (i-j) : Nat) : Int) := by
  induction m with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum, ih]
    unfold vote side
    split <;> split <;> omega

theorem b_sum {D : Nat} (hd : G.within D) (u v : G.V) :
    partialSum (G.b u v) D = G.trans v - G.trans u := by
  rw [show G.b u v = (fun t => total G.xs (fun x => vote (G.d x u) (G.d x v) t))
        from funext fun t => b_total u v t]
  rw [sum_total G.xs (fun x => vote (G.d x u) (G.d x v)) D]
  unfold trans
  rw [← total_sub]
  apply total_congr
  intro x
  rw [sum_vote]
  have := hd x u
  have := hd x v
  omega

/-- Only the endpoint itself can win by the full diameter. -/
theorem last_wins (h : G.Valid) {D t : Nat} (hd : G.within D) (ht : D ≤ t+1)
    (u v : G.V) : G.wins u v t = if t < G.d u v then 1 else 0 := by
  unfold wins
  split
  next hlt =>
    rw [← h.once u]
    apply total_congr
    intro x
    by_cases he : x = u
    · subst x; simp [side, (h.zero u u).mpr rfl, hlt]
    · have := hd x v
      have hz : G.d x u ≠ 0 := fun e => he ((h.zero x u).mp e)
      unfold side
      split <;> omega
  next hge =>
    rw [← total_zero G.xs]
    apply total_congr
    intro x
    have := hd x v
    unfold side
    split
    next =>
      have he := (h.zero x u).mp (by omega)
      subst x
      omega
    next => rfl

theorem last_b (h : G.Valid) {D t : Nat} (hd : G.within D) (ht : D ≤ t+1)
    (u v : G.V) : G.b u v t = 0 := by
  unfold b
  rw [last_wins h hd ht, last_wins h hd ht, h.symm u v, Int.sub_self]

theorem finish (h : G.Valid) {D : Nat} (hd : G.within D)
    (hb : G.Through (D-3)) : G.Ultra := by
  apply ultra_iff.mpr
  intro u v t
  by_cases lo : t ≤ D-3
  · exact hb u v t lo
  by_cases hi : D ≤ t+1
  · exact last_b h hd hi u v
  have hn : G.NT := nt_iff.mpr (fun p q k hk => hb p q k (by omega))
  have e := (b_sum hd u v).trans (Int.sub_eq_zero.mpr (transmission h hn u v))
  have z : partialSum (G.b u v) t = 0 :=
    sum_zero (fun k hk => hb u v k (by omega))
  rw [show D = t+1+1 by omega, partialSum, partialSum, z,
    last_b h (t := t+1) hd (by omega)] at e
  omega

/-- Any diameter upper bound works. Taking the actual diameter gives
the advertised dimension max(0,D-3), using truncated natural subtraction. -/
theorem hypercube_iff (h : G.Valid) {D : Nat} (hd : G.within D) :
    (G.cube (D-3)).NT ↔ G.Ultra := by
  rw [cube_test]
  exact ⟨finish h hd, fun hu u v t _ => ultra_iff.mp hu u v t⟩

theorem small_diameter (h : G.Valid) (hd : G.within 3) (hn : G.NT) : G.Ultra :=
  (hypercube_iff h hd).mp hn

end Network

namespace Example

open Network

abbrev Vertex := Fin 24

/-- Vertices 0..11 represent A, 12..23 represent B. -/
def sameRow : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 2 | 4 => 1 | 5 => 3
  | 6 => 4 | 7 => 3 | 8 => 1 | 9 => 2 | 10 => 4 | _ => 2

def crossRow : Nat → Nat
  | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 3 | 4 => 1 | 5 => 2
  | 6 => 4 | 7 => 3 | 8 => 2 | 9 => 2 | 10 => 3 | _ => 3

def dist (x y : Vertex) : Nat :=
  if x.val / 12 = y.val / 12 then sameRow ((y.val + 24 - x.val) % 12)
  else if x.val < 12 then crossRow ((y.val - x.val) % 12)
  else crossRow ((x.val - y.val) % 12)

abbrev graph : Network := ⟨Vertex, List.finRange 24, dist⟩

/-- The edge rule is specified independently of the distance table. -/
def edge (x y : Vertex) : Bool :=
  if x.val / 12 = y.val / 12 then
    let k := (y.val + 24 - x.val) % 12
    k == 4 || k == 8
  else
    let k := (max x.val y.val - min x.val y.val) % 12
    k == 0 || k == 1 || k == 4

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem edge_rule (x y : Vertex) : graph.Adj x y ↔ edge x y = true := by
  change dist x y = 1 ↔ _
  revert x y
  decide +kernel

/-- Encode r^i by i and r^i s by i+12. Right multiplication by each of
Ayre's five generators, in the relation s r = r^(-1) s. -/
def cayley (x y : Vertex) : Bool :=
  [4,8,14,19,22].any fun (g : Nat) =>
    let e := (x.val + (if x.val < 12 then g else 24-g)) % 12
    let layer := (x.val / 12 + g / 12) % 2
    y.val == e + 12 * layer

def label (x : Vertex) : Vertex :=
  let layer := x.val / 12
  ⟨(5*x.val + 2*layer) % 12 + 12*layer, by have := x.isLt; omega⟩

def unlabel (y : Vertex) : Vertex :=
  let layer := y.val / 12
  ⟨(5*(y.val - 2*layer)) % 12 + 12*layer, by have := y.isLt; omega⟩

theorem relabeling :
    (∀ x, unlabel (label x) = x) ∧ (∀ y, label (unlabel y) = y) ∧
    (∀ x y, edge x y = cayley (label x) (label y)) := by decide +kernel

theorem regular : ∀ x : Vertex, (List.finRange 24).countP (edge x) = 5 := by
  decide +kernel

theorem valid : graph.Valid := by
  constructor
  · change ∀ x y : Vertex, dist x y = 0 ↔ x = y
    decide +kernel
  · change ∀ x y : Vertex, dist x y = dist y x
    decide +kernel
  · change ∀ u : Vertex, total (List.finRange 24)
      (fun x => if dist x u = 0 then 1 else 0) = 1
    decide +kernel
  · change ∀ x u v : Vertex, dist u v = 1 → dist x v ≤ dist x u + 1
    decide +kernel
  · have checked : ∀ x v : Vertex, 0 < dist x v →
        (List.finRange 24).any (fun u =>
          decide (dist u v = 1 ∧ dist x v = dist x u + 1)) = true := by
      decide +kernel
    intro x v hp
    obtain ⟨u, _, hu⟩ := List.any_eq_true.mp (checked x v hp)
    have e : dist u v = 1 ∧ dist x v = dist x u + 1 := of_decide_eq_true hu
    exact ⟨u, e⟩

theorem diameter : graph.within 4 ∧ graph.d 0 2 = 4 := by
  change (∀ x y : Vertex, dist x y ≤ 4) ∧ dist 0 2 = 4
  decide +kernel

theorem ordinary : graph.NT := by
  change ∀ x y : Vertex, graph.count x y 0 = graph.count y x 0
  decide +kernel

theorem witness : graph.count 0 2 (-1) = 7 ∧ graph.count 2 0 (-1) = 6 ∧
    graph.count 0 2 0 = 10 ∧ graph.count 2 0 0 = 10 := by decide +kernel

theorem sharp : graph.Valid ∧ graph.within 4 ∧ ¬graph.within 3 ∧ graph.NT ∧ ¬graph.Ultra := by
  refine ⟨valid, diameter.1, ?_, ordinary, ?_⟩
  · intro h
    have e := h 0 2
    rw [diameter.2] at e
    omega
  · intro h
    have e := h 0 2 (-1)
    rw [witness.1, witness.2.1] at e
    omega

theorem product_fails : ¬ graph.prism.NT :=
  fun h => sharp.2.2.2.2 ((hypercube_iff valid diameter.1).mp h)

theorem product_counts :
    graph.prism.count ((0 : Vertex), false) ((2 : Vertex), true) 0 = 21 ∧
    graph.prism.count ((2 : Vertex), true) ((0 : Vertex), false) 0 = 20 := by
  decide +kernel

end Example
end NTBalance

#print axioms NTBalance.Network.Valid.shortest
#print axioms NTBalance.Network.prism_edges
#print axioms NTBalance.Network.Valid.cube_valid
#print axioms NTBalance.Network.cube_test
#print axioms NTBalance.Network.hypercube_iff
#print axioms NTBalance.Network.small_diameter
#print axioms NTBalance.Example.edge_rule
#print axioms NTBalance.Example.relabeling
#print axioms NTBalance.Example.regular
#print axioms NTBalance.Example.sharp
#print axioms NTBalance.Example.product_fails
#print axioms NTBalance.Example.product_counts

