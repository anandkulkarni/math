import Std

/-!
Three positive square roots approaching an integer. Lean 4.19.0, Std only.
The Pell parameters, radicands, norm and all coefficient estimates are over Int.
The gap theorem below is parametric in ordered arithmetic. The interface lists
all the arithmetic laws used, so that no real-number library is required.
-/

set_option maxHeartbeats 1600000
namespace ThreeRoots

def pell : Nat → Int × Int
  | 0 => (1, 2)
  | n + 1 => let (s,t) := pell n; (2*s+t, 3*s+2*t)

def Good (s t : Int) : Prop := 1 ≤ s ∧ s ≤ t ∧ t ≤ 2*s ∧ t*t = 3*(s*s)+1

theorem step (s t : Int) (h : Good s t) : Good (2*s+t) (3*s+2*t) := by
  obtain ⟨_, _, _, _⟩ := h
  refine ⟨by omega, by omega, by omega, ?_⟩
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem sequence (n : Nat) : Good (pell n).1 (pell n).2 ∧
    (n:Int)+1 ≤ (pell n).1 ∧ 3*(pell n).1 ≤ (pell (n+1)).1 ∧
    (pell (n+1)).1 ≤ 4*(pell n).1 := by
  have h : Good (pell n).1 (pell n).2 ∧ (n:Int)+1 ≤ (pell n).1 := by
    induction n with
    | zero => unfold Good; decide
    | succ n ih =>
      have p := step _ _ ih.1
      obtain ⟨⟨_,_,_,_⟩, _⟩ := ih
      simp only [pell, Int.natCast_succ]
      exact ⟨p, by omega⟩
  refine ⟨h.1, h.2, ?_⟩
  obtain ⟨⟨_, _, _, _⟩, _⟩ := h
  simp only [pell]
  omega

def ra (s : Int) := 16*(s*s)-8
def rb (s t : Int) := 4*(s*s)+5-4*t
def rc (s t : Int) := 4*(s*s)+5+4*t
def target (s : Int) := 8*s
def X (m a b c : Int) := m*m+a-b-c
def D (m a b c : Int) := X m a b c * X m a b c - (4*(m*m)*a+4*(b*c))
def F (m a b c : Int) := D m a b c * D m a b c - 64*(m*m)*(a*(b*c))

macro "polyInt" : tactic => `(tactic| (
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.one_mul, Int.mul_one]
  try simp only [← Int.mul_assoc]
  omega))

theorem values (s t : Int) (h : Good s t) :
    X (target s) (ra s) (rb s t) (rc s t) = 72*(s*s)-18 ∧
    D (target s) (ra s) (rb s t) (rc s t) = 32*(32*((s*s)*(s*s))-16*(s*s)+9) ∧
    F (target s) (ra s) (rb s t) (rc s t) = 82944 := by
  have ht := h.2.2.2
  have hm : target s * target s = 64*(s*s) := by unfold target; polyInt
  have hx : X (target s) (ra s) (rb s t) (rc s t) = 72*(s*s)-18 := by
    unfold X
    rw [hm]
    unfold ra rb rc
    omega
  have hp : rb s t * rc s t = 16*((s*s)*(s*s))-8*(s*s)+9 := by
    unfold rb rc
    polyInt
  have hd : D (target s) (ra s) (rb s t) (rc s t) =
      32*(32*((s*s)*(s*s))-16*(s*s)+9) := by
    unfold D
    rw [hx, hm, hp]
    unfold ra
    generalize s*s = z
    polyInt
  refine ⟨hx,hd,?_⟩
  unfold F
  rw [hd,hm,hp]
  unfold ra
  generalize s*s = z
  polyInt

theorem estimates (s t : Int) (h : Good s t) :
    1 ≤ ra s ∧ 1 ≤ rb s t ∧ s*s ≤ rc s t ∧
    ra s ≤ 17*(s*s) ∧ rb s t ≤ 17*(s*s) ∧ rc s t ≤ 17*(s*s) ∧
    ra s ≤ target s * target s ∧
    s*s ≤ X (target s) (ra s) (rb s t) (rc s t) ∧
    (s*s)*(s*s) ≤ D (target s) (ra s) (rb s t) (rc s t) := by
  obtain ⟨hx,hd,_⟩ := values s t h
  rw [hx,hd]
  have hm : target s * target s = 64*(s*s) := by unfold target; polyInt
  rw [hm]
  obtain ⟨hs,_,_,_⟩ := h
  have sz := Int.mul_le_mul_of_nonneg_right hs (show 0 ≤ s by omega)
  rw [Int.one_mul] at sz
  have zz := Int.mul_le_mul_of_nonneg_right (show 1 ≤ s*s by omega) (show 0 ≤ s*s by omega)
  rw [Int.one_mul] at zz
  have e := Int.mul_nonneg (show 0 ≤ s-1 by omega) (show 0 ≤ s-1 by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul] at e
  unfold ra rb rc
  omega

/-- Elementary ordered-ring laws used below. Z denotes the ordered embedding of Int.
The last three equations are the familiar difference and binomial identities. -/
class Laws (R : Type) [Add R] [Sub R] [Mul R] [LE R] where
  Z : Int → R
  embed_add (i j : Int) : Z (i+j) = Z i + Z j
  embed_sub (i j : Int) : Z (i-j) = Z i - Z j
  embed_mul (i j : Int) : Z (i*j) = Z i * Z j
  mono {i j : Int} : i ≤ j → Z i ≤ Z j
  reflect {i j : Int} : Z i ≤ Z j → i ≤ j
  trans {x y z : R} : x ≤ y → y ≤ z → x ≤ z
  refl (x : R) : x ≤ x
  add_ge {x y : R} : Z 0 ≤ y → x ≤ x+y
  add_left {x y : R} : Z 0 ≤ x → y ≤ x+y
  sub_ge {x y : R} : y ≤ x → Z 0 ≤ x-y
  mul_le {x y z w : R} : x ≤ z → y ≤ w → Z 0 ≤ x → Z 0 ≤ y → x*y ≤ z*w
  positive_left {x y : R} : Z 0 ≤ y → Z 0 ≤ x*y → x*y ≠ Z 0 → Z 0 ≤ x
  mul_zero (x : R) : Z 0*x = Z 0
  square_le {x y : R} : Z 0 ≤ y → x*x ≤ y*y → x ≤ y
  assoc (x y z : R) : (x*y)*z = x*(y*z)
  comm (x y : R) : x*y = y*x
  left_comm (x y z : R) : x*(y*z) = y*(x*z)
  sub_rule (x a b c j k : R) : (x+a-j)-(b+c+k) = (x+a-b-c)-(j+k)
  sub_rule' (x a b c : R) : x-(a+b+c) = x-(a+b)-c
  diff (x y : R) : (x-y)*(x+y) = x*x-y*y
  plus (x y : R) : (x+y)*(x+y) = x*x+y*y+Z 2*x*y
  minus (x y : R) : (x-y)*(x-y) = x*x+y*y-Z 2*x*y

section
variable {R : Type} [Add R] [Sub R] [Mul R] [LE R] [Laws R]
open Laws

theorem factor (m a b c : Int) (A B C : R) (ha : A*A=Z a) (hb : B*B=Z b) (hc : C*C=Z c) :
    let j := Z 2 * Z m * A
    let k := Z 2 * B * C
    let u := (Z m-A)+(B+C)
    let v := Z (X m a b c)+(j+k)
    let w := Z (D m a b c)+Z 2*j*k
    ((Z m-A)-(B+C)) * (u * (v * w)) = Z (F m a b c) := by
  intro j k u v w
  have sq (x y z : R) : (x*y*z)*(x*y*z) = (x*x)*(y*y)*(z*z) := by
    simp only [assoc, comm, left_comm]
  have hj : j*j = Z (4*(m*m)*a) := by
    unfold j
    rw [sq, ha, ← embed_mul, ← embed_mul, ← embed_mul, ← embed_mul]
    rfl
  have hk : k*k = Z (4*(b*c)) := by
    unfold k
    rw [sq, hb, hc, assoc, ← embed_mul, ← embed_mul, ← embed_mul]
    rfl
  have h1 : ((Z m-A)-(B+C))*u = Z (X m a b c)-(j+k) := by
    unfold u X j k
    rw [diff, minus, plus, ha, hb, hc, sub_rule]
    simp only [embed_mul, embed_add, embed_sub]
  have h2 : (Z (X m a b c)-(j+k))*v = Z (D m a b c)-Z 2*j*k := by
    unfold v
    rw [diff, plus, hj, hk, sub_rule', ← embed_mul, ← embed_add, ← embed_sub]
    rfl
  have he : (Z 2*j*k)*(Z 2*j*k) = Z (64*(m*m)*(a*(b*c))) := by
    rw [sq,hj,hk,← embed_mul,← embed_mul,← embed_mul]
    congr 1
    polyInt
  rw [← assoc, h1, ← assoc, h2]
  unfold w F
  rw [diff, he, ← embed_mul, ← embed_sub]

theorem nonneg_mul {x y : R} (hx : Z 0 ≤ x) (hy : Z 0 ≤ y) : Z 0 ≤ x*y := by
  have h := mul_le hx hy (refl _) (refl _)
  rwa [mul_zero] at h

theorem nonneg_add {x y : R} (hx : Z 0 ≤ x) (hy : Z 0 ≤ y) : Z 0 ≤ x+y :=
  trans hx (add_ge hy)

/-- Every nonnegative triple of roots of the specified Pell radicands has positive
gap and gap times s^7 at most 82944. The sequence and estimates lemmas give
unbounded s with successive ratio at most four and radicands at most 17 s^2. -/
theorem small_gap (s t : Int) (h : Good s t) (A B C : R)
    (a0 : Z 0 ≤ A) (b0 : Z 0 ≤ B) (c0 : Z 0 ≤ C)
    (ha : A*A=Z (ra s)) (hb : B*B=Z (rb s t)) (hc : C*C=Z (rc s t)) :
    let gap := (Z (target s)-A)-(B+C)
    Z 0 ≤ gap ∧ gap ≠ Z 0 ∧ gap * Z (s*((s*s)*((s*s)*(s*s)))) ≤ Z 82944 := by
  intro gap
  let m := target s
  let a := ra s
  let b := rb s t
  let c := rc s t
  let j : R := Z 2 * Z m * A
  let k : R := Z 2 * B * C
  let u := (Z m-A)+(B+C)
  let v := Z (X m a b c)+(j+k)
  let w := Z (D m a b c)+Z 2*j*k
  have e : gap * (u*(v*w)) = Z 82944 := by
    rw [← (values s t h).2.2]
    exact factor m a b c A B C ha hb hc
  obtain ⟨_,_,sc,_,_,_,am,sx,sd⟩ := estimates s t h
  have hs := h.1
  have hm : (Z 0 : R) ≤ Z m := mono (by unfold m target; omega)
  have h2 : (Z 0 : R) ≤ Z 2 := mono (by decide)
  have hj : Z 0 ≤ j := nonneg_mul (nonneg_mul h2 hm) a0
  have hk : Z 0 ≤ k := nonneg_mul (nonneg_mul h2 b0) c0
  have hau : A ≤ Z m := by
    apply square_le hm
    rw [ha, ← embed_mul]
    exact mono am
  have hu : Z s ≤ u := by
    have hsq : Z s ≤ C := by
      apply square_le c0
      rw [hc, ← embed_mul]
      exact mono sc
    have hBC : C ≤ B+C := by
      exact Laws.add_left b0
    exact trans hsq (trans hBC (Laws.add_left (sub_ge hau)))
  have hv : Z (s*s) ≤ v := trans (mono sx) (add_ge (nonneg_add hj hk))
  have hw : Z ((s*s)*(s*s)) ≤ w := trans (mono sd) (add_ge (nonneg_mul (nonneg_mul h2 hj) hk))
  have sn : (Z 0 : R) ≤ Z s := mono (by omega)
  have sn2 : (Z 0 : R) ≤ Z (s*s) := by rw [embed_mul]; exact nonneg_mul sn sn
  have sn4 : (Z 0 : R) ≤ Z ((s*s)*(s*s)) := by rw [embed_mul]; exact nonneg_mul sn2 sn2
  have lower := mul_le hu (mul_le hv hw sn2 sn4) sn (nonneg_mul sn2 sn4)
  have nn := nonneg_mul sn (nonneg_mul sn2 sn4)
  have nz : (Z 82944 : R) ≠ Z 0 := by
    intro eq
    have hle : (Z 82944 : R) ≤ Z 0 := by rw [eq]; exact refl _
    have := reflect hle
    omega
  have g0 : Z 0 ≤ gap := positive_left (trans nn lower)
    (by rw [e]; exact mono (by decide)) (by rw [e]; exact nz)
  refine ⟨g0, ?_, ?_⟩
  · intro hg
    rw [hg,mul_zero] at e
    exact nz e.symm
  · rw [embed_mul, embed_mul (s*s) ((s*s)*(s*s)), ← e]
    exact mul_le (refl gap) lower g0 nn
end
end ThreeRoots

#print axioms ThreeRoots.sequence
#print axioms ThreeRoots.values
#print axioms ThreeRoots.estimates
#print axioms ThreeRoots.small_gap

namespace ThreeRoots
/-- For every N ≥ 17 one can choose s with N < 272 s² and 17 s² ≤ N. -/
theorem at_scale (N : Int) (hN : 17 ≤ N) :
    ∃ s t : Int, Good s t ∧ 17*(s*s) ≤ N ∧ N < 272*(s*s) := by
  have cross (n : Nat) (hn : N < 17*((pell n).1*(pell n).1)) :
      ∃ s t : Int, Good s t ∧ 17*(s*s) ≤ N ∧ N < 272*(s*s) := by
    induction n with
    | zero =>
      have hz : (pell 0).1 = 1 := rfl
      rw [hz] at hn
      omega
    | succ n ih =>
      by_cases small : N < 17*((pell n).1*(pell n).1)
      · exact ih small
      obtain ⟨hg, _, _, hu⟩ := sequence n
      refine ⟨_,_,hg,by omega,?_⟩
      have hp := (sequence (n+1)).1.1
      have hs := hg.1
      have bound := Int.mul_le_mul hu hu (by omega) (by omega)
      have ident : (4*(pell n).1)*(4*(pell n).1) = 16*((pell n).1*(pell n).1) := by
        generalize (pell n).1 = x
        polyInt
      rw [ident] at bound
      omega
  apply cross N.toNat
  have h := (sequence N.toNat).2.1
  have h1 := (sequence N.toNat).1.1
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ (pell N.toNat).1 by omega)
  rw [Int.one_mul] at h2
  omega

/-- Exact square-root brackets for the three non-axis edges. -/
def bracket (r q : Nat) : Prop :=
  q*q < r*10^200 ∧ r*10^200 < (q+1)*(q+1)

def qa : Nat := 164916064185559999999999997574523731357494539824230283890041564703958914095707472528329658667673445822505596866715
def qb : Nat := 82458032092762679491924312439802859857922584218735057432764722309293473508099958553067063609636664053158530855976
def qc : Nat := 82458032092797320508075689985673408784582875957034658677193712986747612396192568918603277722689890124318510996866

theorem five_city_certificate :
    bracket (5590191387562^2+15515245486778^2) qa ∧
    bracket (7141075053840^2+4122901604639^2) qb ∧
    bracket (7141075053844^2+4122901604639^2) qc ∧
    (76616603028414-19872341495246-23761048696056)*10^100 =
      qa+qb+qc+17361280443 := by
  unfold bracket
  decide
end ThreeRoots

#print axioms ThreeRoots.at_scale
#print axioms ThreeRoots.five_city_certificate
