import Std

/-!
Maximal matchings of phenylene and benzenoid chains. Lean 4.19.0.
The mathematical input is the eight-state transfer rule derived in the note.
This file proves extremal inequalities for the resulting recurrences.
-/
namespace Chains
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

inductive Kind | P | H
inductive Letter | A | B | C
open Kind Letter

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  h : Nat

def start : Kind → Row
  | P => ⟨5, 4, 4, 2, 3, 3, 2, 2⟩
  | H => ⟨2, 1, 1, 3, 2, 2, 1, 1⟩

def step (k : Kind) (x : Letter) (r : Row) : Row :=
  match k, x with
  | P, A =>
    ⟨r.a + r.a + r.a + r.b + r.c + r.d + r.d + r.e + r.e + r.f + r.f + r.g + r.h,
     r.a + r.a + r.a + r.b + r.d + r.d + r.e + r.e + r.f + r.g + r.h,
     r.a + r.a + r.a + r.c + r.d + r.d + r.e + r.f + r.f + r.g + r.h,
     r.a + r.a + r.d + r.e + r.f,
     r.a + r.a + r.c + r.d + r.e + r.f + r.h,
     r.a + r.a + r.b + r.d + r.e + r.f + r.g,
     r.a + r.b + r.d + r.e + r.g,
     r.a + r.c + r.d + r.f + r.h⟩
  | P, B =>
    ⟨r.a + r.a + r.a + r.b + r.c + r.d + r.d + r.e + r.e + r.f + r.f + r.g + r.h,
     r.a + r.a + r.b + r.c + r.d + r.e + r.f + r.f + r.g + r.h,
     r.a + r.a + r.a + r.b + r.d + r.d + r.e + r.e + r.f + r.g + r.h,
     r.a + r.b + r.d + r.e + r.g + r.h,
     r.a + r.a + r.b + r.d + r.d + r.e + r.g + r.g + r.h,
     r.a + r.a + r.c + r.d + r.e + r.f + r.h,
     r.a + r.c + r.f,
     r.a + r.b + r.d + r.e + r.g⟩
  | P, C =>
    ⟨r.a + r.a + r.a + r.b + r.c + r.d + r.d + r.e + r.e + r.f + r.f + r.g + r.h,
     r.a + r.a + r.a + r.c + r.d + r.d + r.e + r.f + r.f + r.g + r.h,
     r.a + r.a + r.b + r.c + r.d + r.e + r.e + r.f + r.g + r.h,
     r.a + r.c + r.d + r.f + r.g + r.h,
     r.a + r.a + r.b + r.d + r.e + r.f + r.g,
     r.a + r.a + r.c + r.d + r.d + r.f + r.g + r.h + r.h,
     r.a + r.c + r.d + r.f + r.h,
     r.a + r.b + r.e⟩
  | H, A =>
    ⟨r.a + r.d + r.e + r.f,
     r.a + r.f,
     r.a + r.e,
     r.a + r.d + r.d + r.e + r.f + r.g + r.h,
     r.b + r.d + r.e + r.g,
     r.c + r.d + r.f + r.h,
     r.c + r.f,
     r.b + r.e⟩
  | H, B =>
    ⟨r.b + r.d + r.e + r.g + r.h,
     r.d + r.e + r.h,
     r.d + r.g + r.h,
     r.a + r.b + r.d + r.e + r.f + r.g + r.h,
     r.a + r.c + r.f,
     r.b + r.d + r.e + r.g,
     r.d + r.e,
     r.c + r.f⟩
  | H, C =>
    ⟨r.c + r.d + r.f + r.g + r.h,
     r.d + r.g + r.h,
     r.d + r.f + r.g,
     r.a + r.c + r.d + r.e + r.f + r.g + r.h,
     r.c + r.d + r.f + r.h,
     r.a + r.b + r.e,
     r.b + r.e,
     r.d + r.f⟩

def closeRow (k : Kind) (r : Row) : Nat :=
  match k with
  | P => r.a + r.a + r.a + r.b + r.c + r.d + r.d + r.e + r.e + r.f + r.f + r.g + r.h
  | H => r.a + r.b + r.c + r.d + r.d + r.e + r.e + r.f + r.f + r.g + r.h

def score (k : Kind) (r : Row) : List Letter → Nat
  | [] => closeRow k r
  | x :: w => score k (step k x r) w

def total (k : Kind) (w : List Letter) := score k (start k) w

def swap (r : Row) : Row := ⟨r.a,r.c,r.b,r.d,r.f,r.e,r.h,r.g⟩
def flip : Letter → Letter
  | A => A
  | B => C
  | C => B

theorem reflect (k : Kind) (r : Row) (w : List Letter) :
    score k (swap r) w = score k r (w.map flip) := by
  induction w generalizing r with
  | nil => cases k <;> simp only [score,closeRow,swap,List.map_nil] <;> omega
  | cons x w ih =>
    have h : step k x (swap r) = swap (step k (flip x) r) := by
      cases k <;> cases x <;> simp only [step,swap,flip] <;> congr 1 <;> omega
    simp only [score,List.map_cons,h,ih]

def above (s r : Row) : Bool :=
  decide (s.a < r.a) &&
  decide (s.b < r.b) &&
  decide (s.c < r.c) &&
  decide (s.d < r.d) &&
  decide (s.e < r.e) &&
  decide (s.f < r.f) &&
  decide (s.g < r.g) &&
  decide (s.h < r.h)

theorem allAbove (k : Kind) (s r : Row) (w : List Letter) (h : above s r = true) :
    score k s w < score k r w := by
  induction w generalizing s r with
  | nil => cases k <;> simp [score,closeRow,above] at * <;> omega
  | cons x w ih =>
    apply ih
    cases k <;> cases x <;> simp [above,step] at * <;> omega

/-- Adaptive comparison of two rows on every possible continuation. -/
def cert (k : Kind) (s r : Row) : Nat → Bool
  | 0 => above s r
  | n+1 => above s r || (decide (closeRow k s < closeRow k r) &&
    cert k (step k A s) (step k A r) n &&
    cert k (step k B s) (step k B r) n &&
    cert k (step k C s) (step k C r) n)

theorem sound (k : Kind) (s r : Row) (n : Nat) (h : cert k s r n = true)
    (w : List Letter) : score k s w < score k r w := by
  induction n generalizing s r w with
  | zero => exact allAbove k s r w h
  | succ n ih =>
    simp only [cert,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨⟨⟨he,ha⟩,hb⟩,hc⟩
    · exact allAbove k s r w h
    · cases w with
      | nil => exact he
      | cons x w =>
        cases x
        · exact ih _ _ ha w
        · exact ih _ _ hb w
        · exact ih _ _ hc w

def run (k : Kind) (x : Letter) (r : Row) : Nat → Row
  | 0 => r
  | n+1 => step k x (run k x r n)

def left (k : Kind) (p : Nat) := run k B (start k) p
def low (k : Kind) (n : Nat) := closeRow k (left k n)

def moves (k : Kind) (r : Row) : Bool :=
  cert k (step k B r) (step k A r) 7 &&
  cert k (swap (step k B r)) (step k C r) 4

def zeroR : Row := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def units : List Row :=
  [⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
   ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
   ⟨0, 0, 0, 1, 0, 0, 0, 0⟩,
   ⟨0, 0, 0, 0, 1, 0, 0, 0⟩,
   ⟨0, 0, 0, 0, 0, 1, 0, 0⟩,
   ⟨0, 0, 0, 0, 0, 0, 1, 0⟩,
   ⟨0, 0, 0, 0, 0, 0, 0, 1⟩]

theorem checkLong (k : Kind) : units.all (fun u => moves k (run k B u 6)) = true := by
  cases k <;> decide +kernel

theorem checkShort (k : Kind) : (List.range 4).all (fun n => moves k (left k (n+2))) = true := by
  cases k <;> decide +kernel

theorem checkFirst (k : Kind) :
    cert k (left k 1) (step k A (start k)) 7 = true ∧
    cert k (left k 2) (step k A (left k 1)) 7 = true := by
  cases k <;> decide +kernel

theorem checkSecond (k : Kind) (x : Letter) :
    cert k (if let C := x then swap (left k 3) else left k 3)
      (step k x (step k C (left k 1))) 4 = true := by
  cases k <;> cases x <;> decide +kernel

def plus (r s : Row) : Row := ⟨r.a + s.a, r.b + s.b, r.c + s.c, r.d + s.d, r.e + s.e, r.f + s.f, r.g + s.g, r.h + s.h⟩

theorem stepPlus (k : Kind) (x : Letter) (r s : Row) :
    step k x (plus r s) = plus (step k x r) (step k x s) := by
  cases k <;> cases x <;> simp only [step,plus] <;> congr 1 <;> omega

theorem scorePlus (k : Kind) (r s : Row) (w : List Letter) :
    score k (plus r s) w = score k r w + score k s w := by
  induction w generalizing r s with
  | nil => cases k <;> simp only [score,closeRow,plus] <;> omega
  | cons x w ih => simp only [score,stepPlus,ih]

theorem runPlus (k : Kind) (x : Letter) (r s : Row) (n : Nat) :
    run k x (plus r s) n = plus (run k x r n) (run k x s n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,ih,stepPlus]

theorem runAdd (k : Kind) (x : Letter) (r : Row) (n m : Nat) :
    run k x r (n+m) = run k x (run k x r n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, run, ih, run]

theorem scoreRun (k : Kind) (x : Letter) (r : Row) (n : Nat) (w : List Letter) :
    score k r (List.replicate n x ++ w) = score k (run k x r n) w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',List.append_assoc,ih]
    rfl

/-- Nonnegative integral combinations of basis rows preserve an additive inequality. -/
theorem spanRows (Q : Row → Prop) (hz : Q zeroR)
    (hs : ∀ u ∈ units, ∀ r, Q r → Q (plus u r)) (r : Row) : Q r := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := r
  induction a
  case succ a ih =>
    have t := hs ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ (by simp [units]) _ ih
    simpa only [plus,Nat.zero_add,Nat.one_add] using t
  induction b
  case succ b ih =>
    have t := hs ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ (by simp [units]) _ ih
    simpa only [plus,Nat.zero_add,Nat.one_add] using t
  induction c
  case succ c ih =>
    have t := hs ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ (by simp [units]) _ ih
    simpa only [plus,Nat.zero_add,Nat.one_add] using t
  induction d
  case succ d ih =>
    have t := hs ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ (by simp [units]) _ ih
    simpa only [plus,Nat.zero_add,Nat.one_add] using t
  induction e
  case succ e ih =>
    have t := hs ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ (by simp [units]) _ ih
    simpa only [plus,Nat.zero_add,Nat.one_add] using t
  induction f
  case succ f ih =>
    have t := hs ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ (by simp [units]) _ ih
    simpa only [plus,Nat.zero_add,Nat.one_add] using t
  induction g
  case succ g ih =>
    have t := hs ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ (by simp [units]) _ ih
    simpa only [plus,Nat.zero_add,Nat.one_add] using t
  induction h
  case succ h ih =>
    have t := hs ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ (by simp [units]) _ ih
    simpa only [plus,Nat.zero_add,Nat.one_add] using t
  exact hz

def better (k : Kind) (r : Row) (w : List Letter) : Prop :=
  score k (step k B r) w ≤ score k (step k A r) w ∧
  score k (swap (step k B r)) w ≤ score k (step k C r) w

theorem fromMoves (k : Kind) (r : Row) (w : List Letter) (h : moves k r = true) :
    better k r w := by
  rw [moves,Bool.and_eq_true] at h
  exact ⟨Nat.le_of_lt (sound _ _ _ _ h.1 w), Nat.le_of_lt (sound _ _ _ _ h.2 w)⟩

theorem long (k : Kind) (r : Row) (w : List Letter) : better k (run k B r 6) w := by
  apply spanRows (fun t => better k (run k B t 6) w) _ _ r
  · cases k <;> exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · intro u hu s hs
    have h := fromMoves k _ w (List.all_eq_true.mp (checkLong k) u hu)
    have sw (l m : Row) : swap (plus l m) = plus (swap l) (swap m) := rfl
    simp only [better,runPlus,stepPlus,sw,scorePlus] at h hs ⊢
    exact ⟨Nat.add_le_add h.1 hs.1,Nat.add_le_add h.2 hs.2⟩

theorem twoUp (k : Kind) (n : Nat) (w : List Letter) (hn : 2 ≤ n) :
    better k (left k n) w := by
  by_cases h : n < 6
  · have t := List.all_eq_true.mp (checkShort k) (n-2) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel hn] at t
    exact fromMoves k _ w t
  · rw [show n = n-6+6 by omega, left, runAdd]
    exact long k _ w

theorem straight (k : Kind) (p : Nat) (w : List Letter) :
    score k (left k (p+1)) w ≤ score k (step k A (left k p)) w := by
  match p with
  | 0 => exact Nat.le_of_lt (sound _ _ _ _ (checkFirst k).1 w)
  | 1 => exact Nat.le_of_lt (sound _ _ _ _ (checkFirst k).2 w)
  | n+2 => exact (twoUp k (n+2) w (by omega)).1

/-- With p initial left turns fixed, the all-left completion minimizes the count. -/
theorem completeLeft (k : Kind) (n : Nat) (p : Nat) (w : List Letter) (hw : w.length = n) :
    low k (p+n) ≤ score k (left k p) w := by
  induction n using Nat.strongRecOn generalizing p w with
  | ind n ih =>
    subst n
    cases w with
    | nil => exact Nat.le_refl _
    | cons x w =>
      have h : low k (p + (x::w).length) ≤ score k (left k (p+1)) w := by
        rw [show p + (x::w).length = p+1+w.length by simp; omega]
        exact ih w.length (by simp) _ _ rfl
      have t : low k (p + (x::w).length) ≤ score k (swap (left k (p+1))) w := by
        rw [reflect,show p + (x::w).length = p+1+(w.map flip).length by simp; omega]
        exact ih (w.map flip).length (by simp) _ _ rfl
      cases x with
      | A => exact Nat.le_trans h (straight k p w)
      | B => exact h
      | C =>
        match p with
        | 0 =>
          have e : step k C (left k 0) = swap (left k 1) := by cases k <;> rfl
          rw [score, e]
          exact t
        | 1 =>
          cases w with
          | nil => cases k <;> decide +kernel
          | cons x w =>
            have q := sound _ _ _ _ (checkSecond k x) w
            apply Nat.le_trans _ (Nat.le_of_lt q)
            have u : low k (1 + (C :: x :: w).length) ≤ score k (left k 3) w := by
              rw [show 1 + (C :: x :: w).length = 3 + w.length by simp; omega]
              exact ih w.length (by simp; omega) _ _ rfl
            have v : low k (1 + (C :: x :: w).length) ≤ score k (swap (left k 3)) w := by
              rw [reflect,show 1 + (C :: x :: w).length = 3 + (w.map flip).length by simp; omega]
              exact ih (w.map flip).length (by simp; omega) _ _ rfl
            cases x
            · exact u
            · exact u
            · exact v
        | j+2 => exact Nat.le_trans t (twoUp k (j+2) w (by omega)).2

/-- P is the phenylene minimum, H is the Došlić–Short inequality. -/
theorem heliceneMin (k : Kind) (w : List Letter) :
    total k (List.replicate w.length B) ≤ total k w := by
  have h := completeLeft k w.length 0 w rfl
  rw [Nat.zero_add] at h
  unfold total
  rw [← List.append_nil (List.replicate w.length B), scoreRun]
  exact h

def bent : List Letter := [A,A,B,A,A,B,A,A,B,A,A,B,A,A]

theorem witness :
    total P bent = 434700017131123 ∧
    total P (List.replicate 14 A) = 434690779328099 ∧
    total P (List.replicate bent.length A) < total P bent := by decide +kernel


def readRow (k : Kind) (r : Row) : List Letter → Row
  | [] => r
  | x::w => readRow k (step k x r) w

theorem splitScore (k : Kind) (u w : List Letter) (r : Row) :
    score k r (u ++ w) = score k (readRow k r u) w := by
  induction u generalizing r with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append,score,readRow,ih]

theorem repAdd (n m : Nat) (x : Letter) :
    List.replicate (n+m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.succ_add, List.replicate_succ, ih, List.cons_append]

/-- Three straight extensions make the inequality independent of the remaining word. -/
theorem arbitrarySuffix (w : List Letter) :
    total P (List.replicate 17 A ++ w) < total P (bent ++ (List.replicate 3 A ++ w)) := by
  unfold total
  rw [scoreRun,splitScore,scoreRun]
  apply allAbove
  decide +kernel

theorem counterFamily (n : Nat) :
    total P (List.replicate (14+n) A) < total P (bent ++ List.replicate n A) := by
  unfold total
  rw [repAdd,scoreRun,splitScore]
  match n with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | n+3 =>
    rw [Nat.add_comm n 3,repAdd,scoreRun,scoreRun]
    apply allAbove
    decide +kernel

#print axioms heliceneMin
#print axioms witness
#print axioms arbitrarySuffix
#print axioms counterFamily
end Chains
