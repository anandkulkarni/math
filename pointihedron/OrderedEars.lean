import Std
/-!
The ordered-ear lower bound, with no geometry or enumeration in the proof.
A state records just the internal diagonals. We require only the number of
diagonals, their label range, and necessary local conditions on a flip.
The proof therefore covers a relaxation of the polygon flip graph.
-/
namespace OrderedEars
abbrev Chord := Nat × Nat
structure State (m : Nat) where
  ds : List Chord
  count : ds.length = m - 3
  valid : ∀ e ∈ ds, 1 ≤ e.1 ∧ e.1 + 1 < e.2 ∧ e.2 ≤ m

variable {m : Nat}
def Fan (i : Nat) (t : State m) : Prop :=
  ∀ e ∈ t.ds, e.1 = i ∨ e.2 = i

def Ear (i : Nat) (t : State m) : Prop :=
  (∀ e ∈ t.ds, e.1 ≠ i ∧ e.2 ≠ i) ∧
  (2 ≤ i → i < m → (i-1, i+1) ∈ t.ds)

-- In a quadrilateral a < c < b < d, side ad is a diagonal if a > 1.
def Interleave (x y : Chord) (l : List Chord) : Prop :=
  x.1 < y.1 ∧ y.1 < x.2 ∧ x.2 < y.2 ∧ (x.1 = 1 ∨ (x.1,y.2) ∈ l)

def Flip (t u : State m) : Prop :=
  ∃ (x y : Chord) (l : List Chord),
    t.ds.Perm (x :: l) ∧ u.ds.Perm (y :: l) ∧
    (Interleave x y l ∨ Interleave y x l)

inductive Walk : State m → State m → Nat → Prop where
  | nil (t) : Walk t t 0
  | cons {t u v n} : Flip t u → Walk u v n → Walk t v (n+1)

theorem telescope {f : State m → Int}
    (step : ∀ {t u}, Flip t u → f u ≤ f t + 1)
    {t u : State m} {n} (h : Walk t u n) : f u ≤ f t + n := by
  induction h with
  | nil => simp
  | cons h _ ih => have := step h; omega

def total (w : Chord → Int) (t : State m) : Int := (t.ds.map w).sum

theorem permSum {l r : List Int} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem splitSum {t : State m} {x : Chord} {l : List Chord}
    (p : t.ds.Perm (x::l)) (w : Chord → Int) :
    total w t = w x + (l.map w).sum := by
  unfold total
  rw [permSum (p.map w)]
  simp

theorem constantSum {t : State m} {w : Chord → Int} {z : Int}
    (h : ∀ e ∈ t.ds, w e = z) : total w t = ↑(m-3 : Nat) * z := by
  have aux : ∀ l : List Chord, (∀ e ∈ l, w e = z) → (l.map w).sum = ↑l.length * z := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := hl x (by simp)
      have ht := ih (by intro e he; exact hl e (by simp [he]))
      simp [hx, ht, Int.add_mul, Int.add_comm]
  unfold total
  rw [aux t.ds h, t.count]

theorem fanEar {i n} {t u : State m} (p : Walk t u n)
    (ends : (Fan i t ∧ Ear i u) ∨ (Ear i t ∧ Fan i u)) : m-3 ≤ n := by
  let w := fun e : Chord => if e.1 = i ∨ e.2 = i then (1:Int) else 0
  have unit : ∀ {a b : State m}, Flip a b → total w b ≤ total w a + 1 ∧
      -total w b ≤ -total w a + 1 := by
    rintro a b ⟨x,y,l,pa,pb,_⟩
    rw [splitSum pa, splitSum pb]
    unfold w
    split <;> split <;> omega
  have h1 := telescope (f := total w) (fun h => (unit h).1) p
  have h2 := telescope (f := fun s => -total w s) (fun h => (unit h).2) p
  dsimp only at h2
  have f : ∀ s : State m, Fan i s → total w s = ↑(m-3 : Nat) := by
    intro s hs
    simpa using (constantSum (t := s) (w := w) (z := 1) (by
      intro e he; simp [w, hs e he]))
  have g : ∀ s : State m, Ear i s → total w s = 0 := by
    intro s hs
    simpa using (constantSum (t := s) (w := w) (z := 0) (by
      intro e he; simp [w, (hs.1 e he).1, (hs.1 e he).2]))
  rcases ends with ⟨a,b⟩ | ⟨a,b⟩
  · have := f t a; have := g u b; omega
  · have := g t a; have := f u b; omega

def wt (i : Nat) (e : Chord) : Int :=
  (if e.1 ≤ i then 1 else 0) + (if e.2 ≤ i then 1 else 0)

def RightArc (i : Nat) (e : Chord) : Prop := 2 ≤ i ∧ e.1 = i ∧ i+1 < e.2
def Ready (i : Nat) (t : State m) : Prop := ∃ e ∈ t.ds, RightArc i e

open Classical in
noncomputable def bonus (i : Nat) (t : State m) : Int := if Ready i t then 1 else 0
noncomputable def score (i : Nat) (t : State m) := total (wt i) t + bonus i t

theorem oneStep {t u : State m} (i : Nat) (h : Flip t u) :
    score i u ≤ score i t + 1 := by
  obtain ⟨x,y,l,pt,pu,hxy⟩ := h
  unfold score
  rw [splitSum pt, splitSum pu]
  have w : wt i y ≤ wt i x + 1 := by
    unfold wt
    rcases hxy with ⟨_,_,_,_⟩ | ⟨_,_,_,_⟩ <;> (repeat' split) <;> omega
  unfold bonus
  split <;> split
  · omega
  · rename_i hu ht
    obtain ⟨e,he,hr⟩ := hu
    rw [pu.mem_iff, List.mem_cons] at he
    rcases he with rfl | he
    · obtain ⟨hi,h1,h2⟩ := hr
      rcases hxy with ⟨_,_,_,_⟩ | ⟨_,_,_,hd⟩
      · unfold wt; (repeat' split) <;> omega
      · rcases hd with hd | hd
        · omega
        · exact False.elim (ht ⟨_,pt.mem_iff.mpr (List.mem_cons_of_mem _ hd),
            hi,h1,by simp; omega⟩)
    · exact False.elim (ht ⟨e,pt.mem_iff.mpr (List.mem_cons_of_mem _ he),hr⟩)
  · omega
  · omega

theorem noBonus {i} {t : State m} (h : Ear i t) : bonus i t = 0 := by
  have hn : ¬Ready i t := by
    rintro ⟨e,he,_,rfl,_⟩
    exact (h.1 e he).1 rfl
  simp [bonus,hn]

theorem atEar {i} {t : State m} (hm : i+1 < m) (h : Ear (i+1) t) :
    score i t = score (i+1) t + (if 2 ≤ i then 1 else 0) := by
  have w : total (wt i) t = total (wt (i+1)) t := by
    unfold total
    congr 1
    apply List.map_congr_left
    intro e he
    obtain ⟨ha,hb⟩ := h.1 e he
    unfold wt
    repeat' split <;> try omega
  unfold score
  rw [w, noBonus h, Int.add_zero]
  by_cases hi : 2 ≤ i
  · have hr : Ready i t := by
      have he := h.2 (by omega) hm
      exact ⟨_,he,hi,by simp,by simp⟩
    simp [bonus,hi,hr]
  · have hn : ¬Ready i t := fun ⟨_,_,q,_⟩ => hi q
    simp [bonus,hi,hn]

theorem first {t : State m} (h : Ear 1 t) : score 1 t = 0 := by
  have hz : total (wt 1) t = ↑(m-3 : Nat) * (0:Int) := by
    apply constantSum
    intro e he
    obtain ⟨a,b,c⟩ := t.valid e he
    have := (h.1 e he).1
    simp [wt, show ¬e.1 ≤ 1 by omega, show ¬e.2 ≤ 1 by omega]
  simp [score,noBonus h,hz]

theorem last {t : State m} {i} (hi : i+1=m) (h : Ear m t) :
    score i t = ↑(m-3 : Nat) * (2:Int) := by
  have hn : ¬Ready i t := by
    rintro ⟨e,he,_,_,hz⟩
    have := (t.valid e he).2.2
    omega
  simp only [score,bonus,if_neg hn,Int.add_zero]
  apply constantSum
  intro e he
  obtain ⟨a,b,c⟩ := t.valid e he
  have := (h.1 e he).2
  simp [wt,show e.1 ≤ i by omega,show e.2 ≤ i by omega]

-- Starting just after ear i, see i+1 through m, in that order.
inductive Sweep : Nat → State m → State m → Nat → Prop where
  | finish {i t u n} : i+1 = m → Walk t u n → Ear m u → Sweep i t u n
  | more {i t u v r s} : i+1 < m → Walk t u r → Ear (i+1) u →
      Sweep (i+1) u v s → Sweep i t v (r+s)

theorem sweepBound {i n} {t u : State m} (h : Sweep i t u n) :
    ↑(m-3 : Nat) * (2:Int) + ↑(m - 1 - max i 2 : Nat) ≤ score i t + n := by
  induction h with
  | @finish i t u n hi p e =>
    have hn := telescope (f := score i) (fun q => oneStep i q) p
    rw [last hi e] at hn
    omega
  | @more i t u v r s hi p e _ ih =>
    have hn := telescope (f := score i) (fun q => oneStep i q) p
    rw [atEar hi e] at hn
    split at hn <;> omega

theorem orderedEars {a b c d : State m} {r s t : Nat}
    (f : Fan 1 a) (p : Walk a b r) (e : Ear 1 b)
    (q : Sweep 1 b c s) (g : Ear m c) (z : Walk c d t) (k : Fan m d) :
    5 * (m-3) ≤ r+s+t := by
  have h₁ := fanEar (i := 1) p (Or.inl ⟨f,e⟩)
  have h₂ := sweepBound q
  rw [first e] at h₂
  have h₃ := fanEar (i := m) z (Or.inr ⟨g,k⟩)
  omega

#print axioms orderedEars
end OrderedEars
