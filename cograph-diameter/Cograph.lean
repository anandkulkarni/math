import Std
set_option autoImplicit false
namespace Cograph
open Sum
abbrev Cost (A : Type) := A → A → List A → Nat
variable {A B : Type}

-- A budgeted path. A swap is priced using only the remaining suffix.
inductive W (c : Cost A) : List A → List A → Nat → Prop where
| nil (x) : W c x x 0
| swap (a b t) : W c (a::b::t) (b::a::t) (c a b t)
| pre (a) {x y n} : W c x y n → W c (a::x) (a::y) n
| rev {x y n} : W c x y n → W c y x n
| add {x y z n m} : W c x y n → W c y z m → W c x z (n+m)
| up {x y n m} : W c x y n → n ≤ m → W c x y m

variable {c : Cost A} {d : Cost B} {k : Nat}
theorem W.front {x y n} (h : W c x y n) (t : List A) :
    W c (t++x) (t++y) n := by
  induction t with
  | nil => exact h
  | cons a _ ih => exact ih.pre a

theorem W.embed {x y n} (h : W c x y n) (f : A → B)
    (e : ∀ a b t, d (f a) (f b) (t.map f) = c a b t) :
    W d (x.map f) (y.map f) n := by
  induction h with
  | nil => exact .nil _
  | swap a b t => rw [← e]; exact .swap _ _ _
  | pre _ _ ih => exact ih.pre _
  | rev _ ih => exact ih.rev
  | add _ _ i j => exact i.add j
  | up _ le ih => exact ih.up le

-- k=0 for union, k=1 for join. Same-side swaps with a mixed
-- suffix are conservatively charged one even for disjoint union.
def combine (k : Nat) (c : Cost A) (d : Cost B) : Cost (A ⊕ B)
| .inl a, .inl b, t =>
  if t.all Sum.isLeft then c a b (t.filterMap getLeft?) else 1
| .inr a, .inr b, t =>
  if t.all Sum.isRight then d a b (t.filterMap getRight?) else 1
| _, _, _ => k

theorem left (a b : A) (t : List A) :
    combine k c d (inl a) (inl b) (t.map inl) = c a b t := by
  have h : (t.map (@inl A B)).all Sum.isLeft = true ∧
      (t.map (@inl A B)).filterMap getLeft? = t := by
    induction t <;> simp_all [Sum.isLeft, getLeft?]
  simp [combine,h.1,h.2]
theorem right (a b : B) (t : List B) :
    combine k c d (inr a) (inr b) (t.map inr) = d a b t := by
  have h : (t.map (@inr A B)).all Sum.isRight = true ∧
      (t.map (@inr A B)).filterMap getRight? = t := by
    induction t <;> simp_all [Sum.isRight, getRight?]
  simp [combine,h.1,h.2]

theorem slide {f : B → A} (a : A) (l : List B) (t : List A)
    (e : ∀ b s, c a (f b) s = k) :
    W c (a::(l.map f ++ t)) (l.map f ++ a::t) (l.length*k) := by
  induction l with
  | nil => simp; exact .nil _
  | cons b l ih =>
    simp only [List.map_cons,List.cons_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [Nat.add_comm]
    have h := W.swap (c := c) a (f b) (l.map f ++ t)
    rw [e] at h
    exact h.add (ih.pre _)

abbrev L (x : List (A ⊕ B)) := x.filterMap getLeft?
abbrev R (x : List (A ⊕ B)) := x.filterMap getRight?
abbrev LR (a : List A) (b : List B) : List (A ⊕ B) := a.map inl ++ b.map inr
abbrev RL (a : List A) (b : List B) : List (A ⊕ B) := b.map inr ++ a.map inl

theorem splitCost (x : List (A ⊕ B)) :
    ∃ i j, i+j = (L x).length * (R x).length * k ∧
    W (combine k c d) x (LR (L x) (R x)) i ∧
    W (combine k c d) x (RL (L x) (R x)) j := by
  induction x with
  | nil => exact ⟨0,0,by simp [L,R],.nil _,.nil _⟩
  | cons z x ih =>
    obtain ⟨i,j,h,u,v⟩ := ih
    cases z with
    | inl a =>
      refine ⟨i,j+(R x).length*k,?_,u.pre _,(v.pre _).add
        (slide (f := inr) (inl a) (R x) ((L x).map inl) (by intros; rfl))⟩
      change i+(j+_) = ((L x).length+1)*(R x).length*k
      rw [← Nat.add_assoc,h,Nat.add_mul,Nat.one_mul,Nat.add_mul]
    | inr b =>
      refine ⟨i+(L x).length*k,j,?_,(u.pre _).add
        (slide (f := inl) (inr b) (L x) ((R x).map inr) (by intros; rfl)),v.pre _⟩
      change i+_+j = (L x).length*((R x).length+1)*k
      rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,← h]
      omega

theorem cross (a : List A) (b : List B) :
    W (combine k c d) (LR a b) (RL a b) (a.length*b.length*k) := by
  induction a with
  | nil => simp [LR,RL]; exact .nil _
  | cons z a ih =>
    rw [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_mul]
    exact (ih.pre _).add (slide (f := inr) (inl z) b (a.map inl) (by intros; rfl))

theorem bridge {a a' : List A} {b b' : List B} {n m : Nat}
    (u : W c a a' n) (v : W d b b' m) :
    W (combine k c d) (LR a b) (RL a' b') (m+a.length*b'.length*k+n) :=
  (((v.embed inr right).front (a.map inl)).add (cross a b')).add
    ((u.embed inl left).front (b'.map inr))

def Bound (c : Cost A) (s : List A) (n : Nat) :=
  ∀ x y, x.Perm s → y.Perm s → W c x y n

theorem compose {s : List A} {t : List B} {n m : Nat}
    (u : Bound c s n) (v : Bound d t m) (k : Nat) :
    Bound (combine k c d) (LR s t) (n+m+2*(s.length*t.length*k)) := by
  intro x y hx hy
  have hl : L (LR s t) = s := by
    simp [L,LR,List.filterMap_map,Function.comp_def,getLeft?]
  have hr : R (LR s t) = t := by
    simp [R,LR,List.filterMap_map,Function.comp_def,getRight?]
  have xl : (L x).Perm s := hl ▸ hx.filterMap getLeft?
  have yl : (L y).Perm s := hl ▸ hy.filterMap getLeft?
  have xr : (R x).Perm t := hr ▸ hx.filterMap getRight?
  have yr : (R y).Perm t := hr ▸ hy.filterMap getRight?
  obtain ⟨i,j,h,p,q⟩ := splitCost (c:=c) (d:=d) (k:=k) x
  obtain ⟨a,b,g,r,w⟩ := splitCost (c:=c) (d:=d) (k:=k) y
  have f := (p.add (bridge (u _ _ xl yl) (v _ _ xr yr))).add w.rev
  have z := (r.add (bridge (u _ _ yl xl) (v _ _ yr xr))).add q.rev
  rw [xl.length_eq,xr.length_eq] at h
  rw [yl.length_eq,yr.length_eq] at g
  rw [xl.length_eq,yr.length_eq] at f
  rw [yl.length_eq,xr.length_eq] at z
  by_cases e : i ≤ a
  · exact f.up (by omega)
  · exact z.rev.up (by omega)

-- Cotrees: a vertex, or a binary node with join flag k.
inductive Cotree : {A : Type} → Cost A → List A → Nat → Prop where
| leaf : Cotree (fun (_ _ : Unit) _ => 1) [()] 0
| node {X Y : Type} {f : Cost X} {g : Cost Y} {s : List X} {t : List Y}
    {e h : Nat} (k : Nat) (hk : k ≤ 1) :
    Cotree f s e → Cotree g t h →
    Cotree (combine k f g) (LR s t) (e+h+s.length*t.length*k)

theorem diameter {s : List A} {e : Nat} (h : Cotree c s e) : Bound c s (2*e) := by
  induction h with
  | leaf =>
    intro x y hx hy
    have a := List.perm_singleton.mp hx
    have b := List.perm_singleton.mp hy
    subst x; subst y; exact .nil _
  | node k _ _ _ u v =>
    rw [Nat.mul_add,Nat.mul_add]
    exact compose u v k
#print axioms compose
#print axioms diameter
end Cograph
