import Std

/-!
# An additive Hirsch bound in terms of the second g-number
Partial formalization for Anand Kulkarni, 16 December 2026.
Developed by OpenAI Codex. Lean v4.19.0. No external dependencies.

The geometry is not a formal hypothesis-free theorem in this file.
The first two namespaces prove finite graph statements under explicit
geometric inputs. The final namespace proves a conditional transfer
theorem and a finite reduction from numerical profiles. The manuscript
supplies the topology, algebra, incidence conditions and their connection
to those profiles. No instance for arbitrary homology spheres is asserted
in Lean. All inputs are local theorem parameters.
-/
/-!
The path argument in Lemma 2.1, formulated for a diagram of two graphs.
A and B are the allowed facets of the contracted and expanded graphs. The
forbidden facet and its image have already been deleted. P indexes facets
containing both split labels, X the ordinary vertex labels (omit w or a,b).

Diagram.transfer_of_routes assumes the local incidences and a walk
between any two interface facets of length at most their label gap.
Diagram.transfer also proves this local bound for simplex boundaries
and cycles on at most five vertices, given the one-step adjacency rules.
Both theorems build walks, allow repeated visits to the split region,
and handle endpoints of either kind. Neither establishes that contraction
of an edge in a homology sphere yields the diagram or preserves topology.
The argument for general links with at most d+1 vertices to satisfy the
interface routing hypothesis is outside this file.
The file uses the Lean 4.19.0 standard library only.
-/

namespace HirschLift

variable {A B P X : Type}

inductive Walk (e : A → A → Prop) (x : A) : A → Nat → Prop
  | stop : Walk e x x 0
  | step {y z : A} {n : Nat} : Walk e x y n → e y z → Walk e x z (n+1)

def Near (e : A → A → Prop) (x y : A) (k : Nat) : Prop :=
  ∃ n, n ≤ k ∧ Walk e x y n

def DiameterLE (e : A → A → Prop) (k : Nat) : Prop :=
  ∀ x y, Near e x y k

section WalkFacts
variable {e : A → A → Prop} {x y z : A} {n k : Nat}

theorem Walk.prepend (h : Walk e y z n) (s : e x y) : Walk e x z (n+1) := by
  induction h with
  | stop => exact .step .stop s
  | step _ t ih => exact .step ih t

theorem Walk.reverse (h : Walk e x y n) (sym : ∀ x y, e x y → e y x) :
    Walk e y x n := by
  induction h with
  | stop => exact .stop
  | step _ t ih => exact ih.prepend (sym _ _ t)

theorem Near.reverse (h : Near e x y k) (sym : ∀ x y, e x y → e y x) :
    Near e y x k := by
  obtain ⟨n, hn, w⟩ := h
  exact ⟨n, hn, w.reverse sym⟩

theorem Near.extend (h : Near e x y k) (s : e y z) : Near e x z (k+1) := by
  obtain ⟨n, hn, w⟩ := h
  exact ⟨n+1, Nat.succ_le_succ hn, .step w s⟩

theorem Near.weaken (h : Near e x y n) (hn : n ≤ k) : Near e x y k := by
  obtain ⟨m, hm, w⟩ := h
  exact ⟨m, Nat.le_trans hm hn, w⟩

end WalkFacts

/-- Number of labels in the first set but absent from the second. -/
def gap : List X → (X → Bool) → (X → Bool) → Nat
  | [], _, _ => 0
  | x::xs, f, g => (if f x && !g x then 1 else 0) + gap xs f g

theorem gap_triangle (xs : List X) (f g h : X → Bool) :
    gap xs f h ≤ gap xs f g + gap xs g h := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases hf : f x <;> cases hg : g x <;> cases hh : h x <;>
      simp [gap, hf, hg, hh] <;> omega

/-- Distinct vertices of a cycle with at most five vertices are adjacent
or have a common neighbor. The proof uses arithmetic for each size. -/
def consecutive {n : Nat} (i j : Fin n) : Prop :=
  (i.val+1) % n = j.val ∨ (j.val+1) % n = i.val

private def cycleCheck (n : Nat) : Prop :=
  ∀ i j : Fin n, i = j ∨ consecutive i j ∨ ∃ k : Fin n, consecutive i k ∧ consecutive k j

private theorem cycle_check (n : Nat) (lo : 3 ≤ n) (hi : n ≤ 5) : cycleCheck n := by
  have h : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  intro i j
  by_cases eq : i = j
  · exact Or.inl eq
  right
  unfold consecutive
  by_cases e : (i.val+1) % n = j.val ∨ (j.val+1) % n = i.val
  · exact Or.inl e
  right
  have hne : i.val ≠ j.val := fun he => eq (Fin.ext he)
  have pos : n > 0 := by omega
  by_cases step : (i.val + 2) % n = j.val
  · refine ⟨⟨(i.val+1) % n, Nat.mod_lt _ pos⟩, Or.inl rfl, Or.inl ?_⟩
    change ((i.val+1)%n+1)%n = j.val
    rw [Nat.mod_add_mod]
    exact step
  · refine ⟨⟨(j.val+1) % n, Nat.mod_lt _ pos⟩, Or.inr ?_, Or.inr rfl⟩
    change ((j.val+1)%n+1)%n = i.val
    rw [Nat.mod_add_mod]
    rcases h with rfl | rfl | rfl <;> omega

/-- A simplex boundary or the edge adjacency graph of a short cycle.
For a cycle, f runs through the interface facets in cyclic order. -/
def Small (e : P → P → Prop) : Prop :=
  (∀ p q, p ≠ q → e p q) ∨
  ∃ n : Nat, 3 ≤ n ∧ n ≤ 5 ∧ ∃ f : Fin n → P,
    (∀ p, ∃ i, f i = p) ∧ (∀ i j, consecutive i j → e (f i) (f j))

theorem small_routes {e : B → B → Prop} {t : P → B}
    (h : Small (fun p q => e (t p) (t q))) (p q : P) : Near e (t p) (t q) 2 := by
  rcases h with h | ⟨n, lo, hi, f, onto, edges⟩
  · by_cases eq : p = q
    · subst q
      exact ⟨0, by decide, .stop⟩
    · exact ⟨1, by decide, .step .stop (h p q eq)⟩
  · obtain ⟨i, rfl⟩ := onto p
    obtain ⟨j, rfl⟩ := onto q
    rcases cycle_check n lo hi i j with eq | adj | ⟨k, a, b⟩
    · subst j
      exact ⟨0, by decide, .stop⟩
    · exact ⟨1, by decide, .step .stop (edges i j adj)⟩
    · exact ⟨2, by decide, .step (.step .stop (edges i k a)) (edges k j b)⟩

/-- The local inputs. An ordinary facet incident with an interface P
contains every label of P and at most one additional ordinary label.
The transition condition concerns a single edge at a time. -/
structure Diagram (A B P X : Type) where
  old : A → A → Prop
  newEdge : B → B → Prop
  revOld : ∀ x y, old x y → old y x
  revNew : ∀ x y, newEdge x y → newEdge y x
  lift : A → B
  seam : P → B
  cover : ∀ z, (∃ x, lift x = z) ∨ (∃ p, seam p = z)
  labels : List X
  facet : A → X → Bool
  face : P → X → Bool
  unit : ∀ x y, old x y → gap labels (facet x) (facet y) ≤ 1
  incident : A → P → Prop
  meet : ∀ x p, incident x p → newEdge (lift x) (seam p)
  contains : ∀ x p, incident x p → gap labels (face p) (facet x) = 0
  ridge : ∀ x p, incident x p → gap labels (facet x) (face p) ≤ 1
  attach : ∀ p, ∃ x, incident x p
  transition : ∀ x y, old x y → newEdge (lift x) (lift y) ∨
                                      ∃ p, incident x p ∧ incident y p

namespace Diagram
variable (D : Diagram A B P X) {x y : A} {n : Nat} {p : P}

/-- Local distance condition. Only paths between interface facets are required. -/
def Routed : Prop :=
  ∀ p q, Near D.newEdge (D.seam p) (D.seam q) (gap D.labels (D.face p) (D.face q))

structure ShortInterface : Prop where
  unique : ∀ p q, gap D.labels (D.face p) (D.face q) = 0 → p = q
  neighbors : ∀ p q, gap D.labels (D.face p) (D.face q) = 1 → D.newEdge (D.seam p) (D.seam q)
  shape : Small (fun p q => D.newEdge (D.seam p) (D.seam q))

theorem seam_path (s : D.ShortInterface) : D.Routed := by
  intro p q
  match h : gap D.labels (D.face p) (D.face q) with
  | 0 =>
    have eq := s.unique p q h
    subst q
    exact ⟨0, Nat.le_refl _, .stop⟩
  | 1 => exact ⟨1, Nat.le_refl _, .step .stop (s.neighbors p q h)⟩
  | k + 2 => exact (small_routes s.shape p q).weaken (by omega)

/-- Starting at the image of an incident facet, at most n labels of the
initial interface can have been lost after n old steps. -/
theorem loss (start : D.incident x p) (w : Walk D.old x y n) :
    gap D.labels (D.face p) (D.facet y) ≤ n := by
  induction w with
  | stop => exact Nat.le_of_eq (D.contains x p start)
  | @step y z n _ yz ih =>
    exact Nat.le_trans (gap_triangle _ _ (D.facet y) _) (Nat.add_le_add ih (D.unit y z yz))

/-- A last change permits replacement of the entire prefix by a walk
inside the interface, followed by one ordinary step. No interval
hypothesis is imposed on the old walk. -/
theorem from_seam (route : D.Routed) (start : D.incident x p) (w : Walk D.old x y n) :
    Near D.newEdge (D.seam p) (D.lift y) (n+1) := by
  induction w with
  | stop =>
    exact ⟨1, Nat.le_refl _, .step .stop (D.revNew _ _ (D.meet x p start))⟩
  | @step y z n prev yz ih =>
    rcases D.transition y z yz with edge | ⟨q, yq, zq⟩
    · exact ih.extend edge
    · have hgap : gap D.labels (D.face p) (D.face q) ≤ n+1 :=
        Nat.le_trans (gap_triangle _ _ (D.facet y) _)
          (Nat.add_le_add (D.loss start prev) (D.ridge y q yq))
      exact ((route p q).weaken hgap).extend (D.revNew _ _ (D.meet z q zq))

/-- For two ordinary endpoints, at the final changed step apply the
previous theorem to the reversed prefix and cross back to the endpoint. -/
theorem ordinary (route : D.Routed) (w : Walk D.old x y n) :
    Near D.newEdge (D.lift x) (D.lift y) (n+1) := by
  induction w with
  | stop => exact ⟨0, by decide, .stop⟩
  | @step y z n prev yz ih =>
    rcases D.transition y z yz with edge | ⟨q, yq, zq⟩
    · exact ih.extend edge
    · have pre := D.from_seam route yq (prev.reverse D.revOld)
      exact (pre.reverse D.revNew).extend (D.revNew _ _ (D.meet z q zq))

/-- Incident old facets cannot be closer than the interface gap minus one.
This handles the case where both endpoints are interface facets, even
when the interface has diameter greater than two. -/
theorem two_ends {q : P} (left : D.incident x p) (right : D.incident y q)
    (w : Walk D.old x y n) :
    gap D.labels (D.face p) (D.face q) ≤ n+1 :=
  Nat.le_trans (gap_triangle _ _ (D.facet y) _)
    (Nat.add_le_add (D.loss left w) (D.ridge y q right))

theorem transfer_of_routes {k : Nat} (route : D.Routed) (oldBound : DiameterLE D.old k) :
    DiameterLE D.newEdge (k+1) := by
  intro a b
  rcases D.cover a with ⟨x, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases D.cover b with ⟨y, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨m, le, w⟩ := oldBound x y
    exact (D.ordinary route w).weaken (Nat.succ_le_succ le)
  · obtain ⟨z, h⟩ := D.attach q
    obtain ⟨m, le, w⟩ := oldBound z x
    exact ((D.from_seam route h w).reverse D.revNew).weaken (Nat.succ_le_succ le)
  · obtain ⟨z, h⟩ := D.attach p
    obtain ⟨m, le, w⟩ := oldBound z y
    exact (D.from_seam route h w).weaken (Nat.succ_le_succ le)
  · obtain ⟨x, left⟩ := D.attach p
    obtain ⟨y, right⟩ := D.attach q
    obtain ⟨m, le, w⟩ := oldBound x y
    exact (route p q).weaken (Nat.le_trans (D.two_ends left right w) (Nat.succ_le_succ le))

theorem transfer {k : Nat} (s : D.ShortInterface) (oldBound : DiameterLE D.old k) :
    DiameterLE D.newEdge (k+1) :=
  D.transfer_of_routes (D.seam_path s) oldBound

end Diagram

#print axioms Diagram.transfer_of_routes
#print axioms Diagram.transfer

end HirschLift

 
/-!
Connected sum estimate, equation (1). A is the side already missing the forbidden
facet E. The gluing nodes a and b are still present in the two input graphs.
Restricting the second graph away from b models avoidance of the gluing facet.
Hypotheses include local crossing edges and the available detour of length
at most H_B in the second side. Its construction by a codimension-two link
cycle and the geometric identification of the two sides remain external.
-/

namespace HirschLift

variable {A B C : Type}

theorem Walk.join {e : A → A → Prop} {x y z : A} {i j : Nat}
    (u : Walk e x y i) (v : Walk e y z j) : Walk e x z (i+j) := by
  induction v with
  | stop => exact u
  | step _ s ih => exact .step ih s

theorem Near.join {e : A → A → Prop} {x y z : A} {i j : Nat}
    (u : Near e x y i) (v : Near e y z j) : Near e x z (i+j) := by
  obtain ⟨m, hm, w⟩ := u
  obtain ⟨n, hn, v⟩ := v
  exact ⟨m+n, Nat.add_le_add hm hn, w.join v⟩

theorem Near.translate {e : A → A → Prop} {f : C → C → Prop}
    {x y : A} {n : Nat} (u : Near e x y n)
    (l : A → C) (h : ∀ x y, e x y → f (l x) (l y)) : Near f (l x) (l y) n := by
  obtain ⟨m, hm, w⟩ := u
  refine ⟨m, hm, ?_⟩
  clear hm
  induction w with
  | stop => exact .stop
  | step _ s ih => exact .step ih (h _ _ s)

def away (e : B → B → Prop) (b : B) (x y : B) : Prop :=
  x ≠ b ∧ y ≠ b ∧ e x y

structure Gluing (A B C : Type) where
  left : A → A → Prop
  right : B → B → Prop
  edge : C → C → Prop
  symLeft : ∀ x y, left x y → left y x
  sym : ∀ x y, edge x y → edge y x
  a : A
  b : B
  l : A → C
  r : B → C
  cover : ∀ z, (∃ x, x ≠ a ∧ l x = z) ∨ (∃ y, y ≠ b ∧ r y = z)
  keepL : ∀ x y, away left a x y → edge (l x) (l y)
  keepR : ∀ x y, away right b x y → edge (r x) (r y)
  cross : ∀ x, x ≠ a → left x a → ∃ y, y ≠ b ∧ right y b ∧ edge (l x) (r y)

namespace Gluing
variable (D : Gluing A B C) {x y : A} {n : Nat}

def RightBound (k : Nat) : Prop :=
  ∀ u v, u ≠ D.b → v ≠ D.b → Near (away D.right D.b) u v k

def Detour (h : Nat) : Prop :=
  ∀ u v, u ≠ D.b → v ≠ D.b → D.right u D.b → D.right v D.b →
    Near (away D.right D.b) u v h

/-- Lift a walk intact or stop at the first entrance to the gluing node.
The exact unused suffix is retained, even for walks with repeated entrances. -/
theorem split (hx : x ≠ D.a) (w : Walk D.left x y n) :
    (y ≠ D.a ∧ Near D.edge (D.l x) (D.l y) n) ∨
    (∃ i j z, i + 1 + j ≤ n ∧ z ≠ D.a ∧ D.left z D.a ∧
       Near D.edge (D.l x) (D.l z) i ∧ Walk D.left D.a y j) := by
  induction w with
  | stop => exact Or.inl ⟨hx, 0, Nat.le_refl _, .stop⟩
  | @step y z n _ yz ih =>
    rcases ih with ⟨hy, pre⟩ | ⟨i, j, t, le, ht, ta, pre, post⟩
    · by_cases hz : z = D.a
      · subst z
        exact Or.inr ⟨n, 0, y, Nat.le_refl _, hy, yz, pre, .stop⟩
      · exact Or.inl ⟨hz, pre.extend (D.keepL y z ⟨hy, hz, yz⟩)⟩
    · exact Or.inr ⟨i, j+1, t, by omega, ht, ta, pre, .step post yz⟩

/-- Replace the final entrance by the matching crossing at no extra cost. -/
theorem reach (hx : x ≠ D.a) (w : Walk D.left x D.a n) :
    ∃ v, v ≠ D.b ∧ D.right v D.b ∧ Near D.edge (D.l x) (D.r v) n := by
  rcases D.split hx w with ⟨bad, _⟩ | ⟨i, j, t, le, ht, ta, pre, _⟩
  · exact False.elim (bad rfl)
  · obtain ⟨v, hv, vb, e⟩ := D.cross t ht ta
    exact ⟨v, hv, vb, (pre.extend e).weaken (by omega)⟩

theorem same {h : Nat} (arc : D.Detour h) (hx : x ≠ D.a) (hy : y ≠ D.a)
    (w : Walk D.left x y n) : Near D.edge (D.l x) (D.l y) (n+h) := by
  rcases D.split hx w with ⟨_, pre⟩ | ⟨i, j, t, le, ht, ta, pre, post⟩
  · exact pre.weaken (by omega)
  · obtain ⟨u, hu, ub, e⟩ := D.cross t ht ta
    obtain ⟨v, hv, vb, last⟩ := D.reach hy (post.reverse D.symLeft)
    have det := (arc u v hu hv ub vb).translate D.r D.keepR
    exact (((pre.extend e).join det).join (last.reverse D.sym)).weaken (by omega)

theorem opposite {ka kb : Nat} (ha : DiameterLE D.left ka) (hb : D.RightBound kb)
    {z : B} (hx : x ≠ D.a) (hz : z ≠ D.b) :
    Near D.edge (D.l x) (D.r z) (ka+kb) := by
  obtain ⟨m, le, w⟩ := ha x D.a
  obtain ⟨u, hu, _, first⟩ := D.reach hx w
  exact (first.weaken le).join ((hb u z hu hz).translate D.r D.keepR)

/-- The sharper oriented estimate uses ka + max(kb, H_B). -/
theorem bound {ka kb h : Nat} (ha : DiameterLE D.left ka) (hb : D.RightBound kb)
    (arc : D.Detour h) : DiameterLE D.edge (ka + max kb h) := by
  intro s t
  rcases D.cover s with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;>
    rcases D.cover t with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · obtain ⟨m, le, w⟩ := ha u v
    exact (D.same arc hu hv w).weaken (by omega)
  · exact (D.opposite ha hb hu hv).weaken (by omega)
  · exact ((D.opposite ha hb hv hu).reverse D.sym).weaken (by omega)
  · exact ((hb u v hu hv).translate D.r D.keepR).weaken (by omega)

theorem gluing {ka kb ha hb : Nat} (leftBound : DiameterLE D.left ka)
    (rightBound : D.RightBound kb) (arc : D.Detour hb) :
    DiameterLE D.edge (max ka ha + max kb hb) := by
  intro s t
  exact (D.bound leftBound rightBound arc s t).weaken (by omega)

end Gluing

#print axioms Gluing.bound
#print axioms Gluing.gluing

end HirschLift


/-!
A cut proof of the path-averaging inequality in Lemma 3.2.

A primal vertex v has an interval [lo v, hi v] of levels, where a level
is a distance from the first facet in the allowed dual graph. The endpoints
are the extrema over allowed facets containing v. Its width is bounded by
the cost of routing through the star of v.

The proof below assumes primal connectivity after deleting at most d
vertices, overlap of intervals across primal edges, and the endpoint
counts supplied by the two facets and their chosen allowed neighbors.
It does not assume the existence of disjoint paths or a lower bound on
the size of a level cut. It does not prove the topological inputs.

Lean 4.19.0, standard library only.
-/

namespace HirschAverage
variable {V : Type}

/-- A walk in the primal graph avoiding a boolean set of removed vertices. -/
inductive Route (edge : V → V → Prop) (removed : V → Bool) : V → V → Prop
  | stay {u} : removed u = false → Route edge removed u u
  | step {u v w} : Route edge removed u v → edge v w →
      removed w = false → Route edge removed u w

/-- Connectivity of the vertex list after any deletion of at most d labels.
In the application vs enumerates the primal vertices once each. -/
def Robust (vs : List V) (edge : V → V → Prop) (d : Nat) : Prop :=
  ∀ removed : V → Bool, vs.countP removed ≤ d →
    ∀ u ∈ vs, ∀ v ∈ vs, removed u = false → removed v = false →
      Route edge removed u v

/-- The interval of v crosses from level i to level i+1. -/
def cut (lo hi : V → Nat) (i : Nat) (v : V) : Bool :=
  decide (lo v ≤ i ∧ i < hi v)

private theorem countMono (vs : List V) (p q : V → Bool)
    (inc : ∀ v ∈ vs, p v = true → q v = true) :
    vs.countP p ≤ vs.countP q := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have step := inc v (by simp)
    have tail := ih (fun w hw => inc w (by simp [hw]))
    rw [List.countP_cons, List.countP_cons]
    by_cases hp : p v = true
    · simp [hp, step hp, tail]
    · simp [hp]
      omega

private theorem survivor (vs : List V) (p q : V → Bool)
    (h : vs.countP q < vs.countP p) :
    ∃ v ∈ vs, p v = true ∧ q v = false := by
  apply Classical.byContradiction
  intro bad
  apply Nat.not_le_of_gt h
  apply countMono
  intro v hv hp
  cases hq : q v with
  | true => rfl
  | false => exact False.elim (bad ⟨v, hv, hp, hq⟩)

/-- A route missing the cut cannot leave the lower side. -/
theorem below {edge : V → V → Prop} {lo hi : V → Nat} {i : Nat}
    (overlap : ∀ u v, edge u v → lo v ≤ hi u)
    {u v : V} (r : Route edge (cut lo hi i) u v)
    (start : lo u ≤ i) : hi v ≤ i := by
  induction r with
  | stay h =>
    simp [cut] at h
    exact h start
  | step _ e h ih =>
    simp [cut] at h
    exact h (Nat.le_trans (overlap _ _ e) ih)

/-- The endpoints supply enough labels on each side of each cut, with
a possible loss of one on the first or the last cut. -/
structure Ends (vs : List V) (lo hi : V → Nat) (d L : Nat) : Prop where
  first : d ≤ vs.countP (fun v => decide (lo v ≤ 0))
  nearFirst : d+1 ≤ vs.countP (fun v => decide (lo v ≤ 1))
  last : d ≤ vs.countP (fun v => decide (L ≤ hi v))
  nearLast : d+1 ≤ vs.countP (fun v => decide (L ≤ hi v + 1))

variable {vs : List V} {lo hi : V → Nat} {edge : V → V → Prop} {d L : Nat}

/-- Every interior cut has size at least d+1. Endpoint losses sum to ≤ 2. -/
theorem cutBound (conn : Robust vs edge d)
    (overlap : ∀ u v, edge u v → lo v ≤ hi u)
    (ends : Ends vs lo hi d L) (i : Nat) (hiL : i < L) :
    d+1 ≤ vs.countP (cut lo hi i) + (if i = 0 then 1 else 0)
      + (if i+1 = L then 1 else 0) := by
  have left : d+1 ≤ vs.countP (fun v => decide (lo v ≤ i)) +
      (if i = 0 then 1 else 0) := by
    by_cases h : i = 0
    · subst i
      simpa using Nat.add_le_add_right ends.first 1
    · rw [if_neg h, Nat.add_zero]
      exact Nat.le_trans ends.nearFirst (countMono _ _ _ (by
        intro v _ hv
        simp only [decide_eq_true_eq] at *
        omega))
  have right : d+1 ≤ vs.countP (fun v => decide (i < hi v)) +
      (if i+1 = L then 1 else 0) := by
    by_cases h : i+1 = L
    · rw [if_pos h]
      apply Nat.add_le_add_right
      exact Nat.le_trans ends.last (countMono _ _ _ (by
        intro v _ hv
        simp only [decide_eq_true_eq] at *
        omega))
    · rw [if_neg h, Nat.add_zero]
      exact Nat.le_trans ends.nearLast (countMono _ _ _ (by
        intro v _ hv
        simp only [decide_eq_true_eq] at *
        omega))
  apply Classical.byContradiction
  intro fail
  obtain ⟨u, hu, hlow, hcu⟩ := survivor vs
    (fun v => decide (lo v ≤ i)) (cut lo hi i) (by omega)
  obtain ⟨v, hv, hhigh, hcv⟩ := survivor vs
    (fun w => decide (i < hi w)) (cut lo hi i) (by omega)
  have route := conn (cut lo hi i) (by omega) u hu v hv hcu hcv
  exact Nat.not_lt_of_ge (below overlap route (of_decide_eq_true hlow))
    (of_decide_eq_true hhigh)

/-- Sum of the portions of all intervals counted through level j. -/
def mass (vs : List V) (lo hi : V → Nat) (j : Nat) : Nat :=
  (vs.map (fun v => min j (hi v) - lo v)).sum

private theorem massZero (vs : List V) (lo hi : V → Nat) :
    mass vs lo hi 0 = 0 := by
  induction vs with
  | nil => simp [mass]
  | cons v vs ih => simpa [mass] using ih

private theorem massStep (vs : List V) (lo hi : V → Nat) (j : Nat) :
    mass vs lo hi (j+1) = mass vs lo hi j + vs.countP (cut lo hi j) := by
  induction vs with
  | nil => simp [mass]
  | cons v vs ih =>
    simp only [mass, List.map_cons, List.sum_cons, List.countP_cons] at *
    simp only [cut, decide_eq_true_eq] at *
    split <;> omega

private theorem massCap (vs : List V) (lo hi cost : V → Nat) (L : Nat)
    (width : ∀ v ∈ vs, hi v ≤ lo v + cost v) :
    mass vs lo hi L ≤ (vs.map cost).sum := by
  induction vs with
  | nil => simp [mass]
  | cons v vs ih =>
    have head := width v (by simp)
    have tail := ih (fun w hw => width w (by simp [hw]))
    simp only [mass, List.map_cons, List.sum_cons] at *
    omega

/-- Conditional path-averaging lemma. Each cut crossing consumes one unit
of one interval. Only the first and last cuts may each lose one unit. -/
theorem average (conn : Robust vs edge d)
    (overlap : ∀ u v, edge u v → lo v ≤ hi u)
    (ends : Ends vs lo hi d L) (cost : V → Nat)
    (width : ∀ v ∈ vs, hi v ≤ lo v + cost v) :
    (d+1) * L ≤ 2 + (vs.map cost).sum := by
  have acc : ∀ j ≤ L, (d+1)*j ≤ mass vs lo hi j +
      (if 0 < j then 1 else 0) + (if j = L then 1 else 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [massZero]
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have step := cutBound conn overlap ends j hj
      rw [Nat.mul_succ, massStep, if_pos (Nat.succ_pos j)]
      rw [if_neg (show j ≠ L by omega)] at prev
      by_cases hj0 : j = 0
      · rw [if_neg (show ¬ 0 < j by omega)] at prev
        rw [if_pos hj0] at step
        omega
      · rw [if_pos (show 0 < j by omega)] at prev
        rw [if_neg hj0] at step
        omega
  have total := acc L (Nat.le_refl L)
  have cap := massCap vs lo hi cost L width
  rw [if_pos rfl] at total
  split at total <;> omega

/-- Hypotheses formulated directly with allowed-facet incidence and levels.
An interval is represented only by its extremizers. The two extra endpoint
labels come from neighboring allowed facets. -/
structure LevelData (vs : List V) (edge : V → V → Prop)
    (d L : Nat) (cost : V → Nat) (F : Type) where
  contains : F → V → Bool
  level : F → Nat
  first : F
  last : F
  levelFirst : level first = 0
  levelLast : level last = L
  rankFirst : vs.countP (contains first) = d
  rankLast : vs.countP (contains last) = d
  extraFirst : ∃ A, level A ≤ 1 ∧
    ∃ u ∈ vs, contains A u = true ∧ contains first u = false
  extraLast : ∃ A, L ≤ level A + 1 ∧
    ∃ u ∈ vs, contains A u = true ∧ contains last u = false
  edgeFacet : ∀ u v, edge u v → ∃ A, contains A u = true ∧ contains A v = true
  low : V → F
  high : V → F
  lowInc : ∀ v, contains (low v) v = true
  highInc : ∀ v, contains (high v) v = true
  minLevel : ∀ A v, contains A v = true → level (low v) ≤ level A
  maxLevel : ∀ A v, contains A v = true → level A ≤ level (high v)
  viaStar : ∀ v, ∀ A B, contains A v = true → contains B v = true →
    level B ≤ level A + cost v

private theorem countExtra (vs : List V) (p q : V → Bool)
    (inc : ∀ v, p v = true → q v = true)
    (extra : ∃ u ∈ vs, p u = false ∧ q u = true) :
    vs.countP p + 1 ≤ vs.countP q := by
  induction vs with
  | nil => simp at extra
  | cons v vs ih =>
    rw [List.countP_cons, List.countP_cons]
    obtain ⟨u, hu, hup, huq⟩ := extra
    rcases List.mem_cons.mp hu with h | h
    · subst u
      have tail := countMono vs p q (fun w _ => inc w)
      simp [hup, huq, tail]
    · have tail := ih ⟨u, h, hup, huq⟩
      by_cases hp : p v = true
      · rw [if_pos hp, if_pos (inc v hp)]
        omega
      · rw [if_neg hp]
        split <;> omega

variable {cost : V → Nat} {F : Type}

/-- Path averaging with endpoint and overlap conditions deduced from
the incidence data, without constructing a family of disjoint paths. -/
theorem averageOfFacets (conn : Robust vs edge d) (a : LevelData vs edge d L cost F) :
    (d+1)*L ≤ 2 + (vs.map cost).sum := by
  let low := fun v => a.level (a.low v)
  let high := fun v => a.level (a.high v)
  have across : ∀ u v, edge u v → low v ≤ high u := by
    intro u v e
    obtain ⟨A, hu, hv⟩ := a.edgeFacet u v e
    exact Nat.le_trans (a.minLevel A v hv) (a.maxLevel A u hu)
  have widths : ∀ v ∈ vs, high v ≤ low v + cost v := by
    intro v _
    exact a.viaStar v _ _ (a.lowInc v) (a.highInc v)
  apply average conn across _ cost widths
  constructor
  · rw [← a.rankFirst]
    apply countMono
    intro v _ hv
    exact decide_eq_true (a.levelFirst ▸ a.minLevel a.first v hv :
      a.level (a.low v) ≤ 0)
  · rw [← a.rankFirst]
    apply countExtra
    · intro v hv
      apply decide_eq_true
      exact Nat.le_trans (a.minLevel a.first v hv) (by rw [a.levelFirst]; omega)
    · obtain ⟨A, hA, u, hu, iA, iu⟩ := a.extraFirst
      exact ⟨u, hu, iu, decide_eq_true (Nat.le_trans (a.minLevel A u iA) hA)⟩
  · rw [← a.rankLast]
    apply countMono
    intro v _ hv
    apply decide_eq_true
    rw [← a.levelLast]
    exact a.maxLevel a.last v hv
  · rw [← a.rankLast]
    apply countExtra
    · intro v hv
      apply decide_eq_true
      rw [← a.levelLast]
      exact Nat.le_trans (a.maxLevel a.last v hv) (Nat.le_succ _)
    · obtain ⟨A, hA, u, hu, iA, iu⟩ := a.extraLast
      exact ⟨u, hu, iu, decide_eq_true (Nat.le_trans hA
        (Nat.add_le_add_right (a.maxLevel A u iA) 1))⟩

private theorem sumDiff (vs : List V) (c h : V → Nat) :
    (vs.map (fun v => (c v : Int) - h v)).sum =
      ((vs.map c).sum : Int) - (vs.map h).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, Int.ofNat_add]
    omega

/-- The signed form in Lemma 3.2. The sum of the local values H_v is
provided by the vertex graph's degree count. -/
theorem signedAverage (conn : Robust vs edge d) (a : LevelData vs edge d L cost F)
    (H g : Nat) (localH : V → Nat)
    (degreeCount : (vs.map localH).sum = (d+1)*H + 2*g) :
    ((d : Int)+1)*((L : Int)-H) ≤ 2*(g : Int)+2 +
      (vs.map (fun v => (cost v : Int) - localH v)).sum := by
  have bound := averageOfFacets conn a
  rw [sumDiff, degreeCount, Int.mul_sub]
  simp [Int.ofNat_add, Int.ofNat_mul]
  have boundInt := Int.ofNat_le.mpr bound
  simp [Int.ofNat_add, Int.ofNat_mul] at boundInt
  omega

#print axioms signedAverage
end HirschAverage


/-!
Arithmetic of the additive Hirsch recurrence. Bounds on the local sum are
written after doubling, so the statements use natural numbers throughout.
-/
namespace Hirsch

theorem rankSlack (g d t : Nat) (hg : 1 ≤ g) (hd : 4*g^2+4 ≤ d)
    (ht : 2*t ≤ 2*(d-1)*g + 3*g*(g+1)) :
    2*g+2 + ((g-1)*t + 4*g*g) ≤ (d+1)*g^2 := by
  have h : 2*t ≤ 2*d*g + 3*g*(g+1) := by
    exact Nat.le_trans ht (Nat.add_le_add_right
      (Nat.mul_le_mul_right g (Nat.mul_le_mul_left 2 (Nat.sub_le d 1))) _)
  obtain ⟨q, eq⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨k, ek⟩ := Nat.exists_eq_add_of_le hd
  have hm := Nat.mul_le_mul_left q h
  clear ht h hd hg
  subst d
  subst g
  rw [show 1+q-1 = q by omega]
  simp only [Nat.pow_succ, Nat.pow_zero, show (4 : Nat) = 1 + 1 + 1 + 1 by rfl,
    show (3 : Nat) = 1 + 1 + 1 by rfl, show (2 : Nat) = 1 + 1 by rfl,
    Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at hm ⊢
  omega

theorem smallSize (g d H : Nat) (hg : 1 ≤ g) (hd : d ≤ 4*g^2+3)
    (hH : 2*H ≤ 2*(d-1)*g + 3*g*(g+1)) : d+H ≤ 8*(g+1)^3 := by
  have _ := hg
  have h : 2*H ≤ 2*(4*g^2+3)*g + 3*g*(g+1) := by
    exact Nat.le_trans hH (Nat.add_le_add_right
      (Nat.mul_le_mul_right g (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.sub_le d 1) hd))) _)
  apply Nat.le_trans (Nat.add_le_add_right hd H)
  clear hH hd
  simp only [Nat.pow_succ, Nat.pow_zero, show (8 : Nat) = 4 + 4 by rfl,
    show (4 : Nat) = 1 + 1 + 1 + 1 by rfl, show (3 : Nat) = 1 + 1 + 1 by rfl,
    show (2 : Nat) = 1 + 1 by rfl, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at h ⊢
  omega

#print axioms rankSlack
#print axioms smallSize

end Hirsch


/-!
Numerical specialization of the finite test. The inputs are the rank
inequality, the two dimension-dependent bounds on the number of vertices,
and a Macaulay expansion of g. No assumption is made about which integer
triples (d,g,n) are geometrically realizable.
-/
namespace Hirsch

/-- The Macaulay raise from degree two to three in the expansion
    g = a choose 2 + b, where 0 ≤ b < a. -/
def macaulayRaise (a b : Nat) : Nat :=
  (a+1)*a*(a-1)/6 + (b+1)*b/2

/-- For 1 ≤ g ≤ 7 the Macaulay raise is at most 11. -/
theorem macaulayAtSeven (g a b : Nat)
    (hg : 1 ≤ g) (h7 : g ≤ 7) (ha : 1 ≤ a) (hb : b < a)
    (hexp : g = a*(a-1)/2 + b) : macaulayRaise a b ≤ 11 := by
  have ha4 : a ≤ 4 := by
    by_cases h : 5 ≤ a
    · have hprod := Nat.mul_le_mul h (show 4 ≤ a-1 by omega)
      omega
    · omega
  unfold macaulayRaise
  by_cases h : a = 4
  · subst a
    have hb1 : b ≤ 1 := by omega
    have hprod := Nat.mul_le_mul (show b+1 ≤ 2 by omega) hb1
    omega
  · have ha3 : a ≤ 3 := by omega
    have htop := Nat.mul_le_mul
      (Nat.mul_le_mul (show a+1 ≤ 4 by omega) ha3) (show a-1 ≤ 2 by omega)
    have hsmall := Nat.mul_le_mul (show b+1 ≤ 3 by omega) (show b ≤ 2 by omega)
    omega

/-- Bounds on rank and vertex count, conditional on the reduction inequalities. -/
theorem finiteAtSeven (g d n a b : Nat)
    (hg : 1 ≤ g) (h7 : g ≤ 7) (ha : 1 ≤ a) (hb : b < a)
    (hexp : g = a*(a-1)/2 + b)
    (hd : 4 ≤ d) (hrank : d+1 ≤ 2*g+2)
    (hsmall : d ≤ 5 → n ≤ (d-1)*g + 3*macaulayRaise a b)
    (hlarge : 6 ≤ d → 2*n ≤ (d-1)*g + 3*macaulayRaise a b) :
    d ≤ 15 ∧ n ≤ 65 := by
  have hM := macaulayAtSeven g a b hg h7 ha hb hexp
  have hd15 : d ≤ 15 := by omega
  refine ⟨hd15, ?_⟩
  by_cases h : d ≤ 5
  · have hs := hsmall h
    have hprod := Nat.mul_le_mul (show d-1 ≤ 4 by omega) h7
    omega
  · have hlo := hlarge (by omega)
    have hprod := Nat.mul_le_mul (show d-1 ≤ 14 by omega) h7
    omega

#print axioms macaulayAtSeven
#print axioms finiteAtSeven

end Hirsch

/-!
The reduction theorem, stated for a family of numerical profiles.
An instance from the paper has rank d, H = n - d, g = g₂, and excess
max(0, D* - H).  The geometric lemmas giving a Step, and the estimate for
small instances, are hypotheses.  This file does not postulate any axiom.
-/
namespace Hirsch

structure Profile where
  d : Nat
  H : Nat
  g : Nat
  excess : Nat

def Profile.n (p : Profile) : Nat := p.d + p.H

def budget (d g : Nat) := 2*(d-1)*g + 3*g*(g+1)

def full (g : Nat) (q : Profile) := if q.g = g then 1 else 0

def total (xs : List Profile) (f : Profile → Nat) := (xs.map f).sum

def Below (S : Profile → Prop) (p q : Profile) :=
  S q ∧ q.n < p.n ∧ q.g ≤ p.g

/-- The assumptions to be discharged by the geometry. The first branch is
    contraction or passage to a common vertex link. The second is a connected
    sum. The last branch uses the stress and averaging inequalities. -/
inductive Step (S Mark : Profile → Prop) (p : Profile) : Prop where
  | descend (q : Profile) (smaller : Below S p q)
      (cost : p.excess ≤ q.excess) : Step S Mark p
  | glue (q r : Profile) (left : Below S p q) (right : Below S p r)
      (weight : q.g+r.g = p.g) (cost : p.excess ≤ q.excess+r.excess) : Step S Mark p
  | core (xs : List Profile) (extra : Mark p) (pos : 1 ≤ p.g)
      (rank : 4 ≤ p.d) (disjoint : p.d ≤ p.H)
      (size : 2*p.H ≤ budget p.d p.g)
      (smaller : ∀ q ∈ xs, Below S p q)
      (mass : 2*total xs Profile.g ≤ budget p.d p.g)
      (universal : total xs (full p.g) ≤ 4*p.g)
      (average : (p.d+1)*p.excess ≤ 2*p.g+2 + total xs Profile.excess) :
      Step S Mark p

def Reductions (S Mark : Profile → Prop) :=
  ∀ p, S p → 0 < p.excess → Step S Mark p

private theorem total_bound (xs : List Profile) (f h : Profile → Nat)
    (le : ∀ q ∈ xs, f q ≤ h q) : total xs f ≤ total xs h := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le x (by simp)) (ih (fun q hq => le q (by simp [hq])))

private theorem scale (xs : List Profile) (f : Profile → Nat) (k : Nat) :
    total xs (fun q => f q * k) = total xs f * k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    rw [ih]

theorem squareBudget (xs : List Profile) (g : Nat) (hg : 1 ≤ g)
    (cap : ∀ q ∈ xs, q.g ≤ g) :
    total xs (fun q => q.g^2) ≤
      (g-1)*total xs Profile.g + total xs (full g)*g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h := ih (fun q hq => cap q (by simp [hq]))
    have hx := cap x (by simp)
    have point : x.g^2 ≤ (g-1)*x.g + full g x*g := by
      by_cases he : x.g = g
      · have e := congrArg (fun z => z*g) (show g-1+1 = g by omega)
        simp only [Nat.add_mul, Nat.one_mul] at e
        simp only [Nat.pow_two, full, if_pos he, he, Nat.one_mul, e, ↓reduceIte]
        <;> omega
      · have m := Nat.mul_le_mul_right x.g (show x.g ≤ g-1 by omega)
        simpa [full, he, Nat.pow_two] using m
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] at h ⊢
    omega

def cost (A : Nat → Nat) (g : Nat) := g^2 * A g

private theorem superadd (A : Nat → Nat) (inc : ∀ i j, i ≤ j → A i ≤ A j)
    (g h : Nat) : cost A g + cost A h ≤ cost A (g+h) := by
  have h1 := Nat.mul_le_mul_left (g^2) (inc g (g+h) (by omega))
  have h2 := Nat.mul_le_mul_left (h^2) (inc h (g+h) (by omega))
  have h3 : g^2+h^2 ≤ (g+h)^2 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
    omega
  unfold cost
  exact Nat.le_trans (Nat.add_le_add h1 h2)
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ h3)

theorem additiveTransfer {S Mark : Profile → Prop} (steps : Reductions S Mark)
    (A : Nat → Nat) (inc : ∀ i j, i ≤ j → A i ≤ A j)
    (one : ∀ i, 1 ≤ A i)
    (small : ∀ q, S q → q.n ≤ 8*(q.g+1)^3 → q.excess ≤ A q.g)
    (p : Profile) (hp : S p) : p.excess ≤ cost A p.g := by
  generalize hn : p.n = n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases bad : 0 < p.excess
    · have recBound : ∀ q, Below S p q → q.excess ≤ cost A q.g := by
        intro q h
        exact ih q.n (by rw [← hn]; exact h.2.1) q h.1 rfl
      cases steps p hp bad with
      | descend q h ex =>
        exact Nat.le_trans ex (Nat.le_trans (recBound q h)
          (Nat.mul_le_mul (Nat.pow_le_pow_left h.2.2 2) (inc _ _ h.2.2)))
      | glue q r h k wt ex =>
        rw [← wt]
        exact Nat.le_trans ex (Nat.le_trans
          (Nat.add_le_add (recBound q h) (recBound r k)) (superadd A inc _ _))
      | core xs _ pos _ _ size down mass univ avg =>
        by_cases low : p.d ≤ 4*p.g^2+3
        · have z := small p hp (smallSize _ _ _ pos low size)
          have z' : 1 ≤ p.g^2 := Nat.pow_le_pow_left pos 2
          exact Nat.le_trans z (Nat.le_mul_of_pos_left _ z')
        · have sq := squareBudget xs p.g pos (fun q h => (down q h).2.2)
          have sl := rankSlack p.g p.d (total xs Profile.g) pos (by omega) mass
          have u := Nat.mul_le_mul_right p.g univ
          have pay : 2*p.g+2 + total xs (fun q => q.g^2) ≤ (p.d+1)*p.g^2 := by omega
          have links := total_bound xs Profile.excess (fun q => q.g^2 * A p.g)
            (fun q h => Nat.le_trans (recBound q (down q h))
              (Nat.mul_le_mul_left _ (inc _ _ (down q h).2.2)))
          rw [scale xs (fun q => q.g^2) (A p.g)] at links
          have budget' := Nat.mul_le_mul_right (A p.g) pay
          rw [Nat.add_mul, Nat.mul_assoc (p.d+1)] at budget'
          have cov := Nat.le_mul_of_pos_right (2*p.g+2) (one p.g)
          apply Nat.le_of_mul_le_mul_left (c := p.d+1) _ (Nat.succ_pos _)
          unfold cost
          omega
    · omega

/-- Mark records extra geometric facts about reduced examples. The proof
    is uniform in that predicate, which can just be True. -/
theorem finiteReduction {S Mark : Profile → Prop} (steps : Reductions S Mark)
    (p : Profile) (hp : S p) (bad : 0 < p.excess) :
    ∃ q, S q ∧ Mark q ∧ 0 < q.excess ∧ 1 ≤ q.g ∧ q.g ≤ p.g ∧
      4 ≤ q.d ∧ q.d+1 ≤ 2*q.g+2 ∧ q.d ≤ q.H ∧ 2*q.H ≤ budget q.d q.g := by
  generalize hn : p.n = n
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have pass : ∀ r, Below S p r → 0 < r.excess →
        ∃ q, S q ∧ Mark q ∧ 0 < q.excess ∧ 1 ≤ q.g ∧ q.g ≤ p.g ∧
          4 ≤ q.d ∧ q.d+1 ≤ 2*q.g+2 ∧ q.d ≤ q.H ∧ 2*q.H ≤ budget q.d q.g := by
      intro r h hr
      obtain ⟨q, s, m, e, x, y, rest⟩ := ih r.n (by rw [← hn]; exact h.2.1) r h.1 hr rfl
      exact ⟨q, s, m, e, x, Nat.le_trans y h.2.2, rest⟩
    cases steps p hp bad with
    | descend q h ex => exact pass q h (by omega)
    | glue q r h k _ ex =>
      by_cases hq : 0 < q.excess
      · exact pass q h hq
      · exact pass r k (by omega)
    | core xs m pos rank disjoint size down _ _ avg =>
      by_cases smaller : ∃ q ∈ xs, 0 < q.excess
      · obtain ⟨q,hq,h⟩ := smaller
        exact pass q (down q hq) h
      · have zero : total xs Profile.excess ≤ 0 := by
          have bound := total_bound xs Profile.excess (fun _ => 0) (by
            intro q hq
            exact Nat.le_of_not_gt (fun h => smaller ⟨q,hq,h⟩))
          have z : total xs (fun _ => 0) = 0 := by
            clear bound
            suffices ∀ ys : List Profile, total ys (fun _ => 0) = 0 from this xs
            intro ys
            induction ys with
            | nil => rfl
            | cons y ys hh => simp [total] at hh ⊢; exact hh
          exact Nat.le_trans bound (Nat.le_of_eq z)
        have lhs := Nat.le_mul_of_pos_right (p.d+1) bad
        exact ⟨p, hp, m, bad, pos, Nat.le_refl _, rank, by omega, disjoint, size⟩

/-- Extra geometric bounds for the stronger form of the reduction.
    An instance is not assumed to exist for every triple. -/
def Sharp (q : Profile) : Prop := ∃ a b : Nat, 1 ≤ a ∧ b < a ∧
  q.g = a*(a-1)/2 + b ∧
  (q.d ≤ 5 → q.n ≤ (q.d-1)*q.g + 3*macaulayRaise a b) ∧
  (6 ≤ q.d → 2*q.n ≤ (q.d-1)*q.g + 3*macaulayRaise a b)

theorem sevenReduction {S : Profile → Prop} (steps : Reductions S Sharp)
    (p : Profile) (hp : S p) (h7 : p.g ≤ 7) (bad : 0 < p.excess) :
    ∃ q, S q ∧ 0 < q.excess ∧ q.g ≤ 7 ∧ q.d ≤ 15 ∧ q.n ≤ 65 := by
  obtain ⟨q, s, ⟨a,b,ha,hb,expn,h4,h5⟩, e, pos, le, d, r, _⟩ :=
    finiteReduction steps p hp bad
  have w := Nat.le_trans le h7
  exact ⟨q,s,e,w,finiteAtSeven _ _ _ _ _ pos w ha hb expn d r h4 h5⟩

#print axioms squareBudget
#print axioms additiveTransfer
#print axioms finiteReduction
#print axioms sevenReduction
end Hirsch

