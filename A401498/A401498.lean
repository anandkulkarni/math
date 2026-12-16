import Mathlib

/-!
# Simple crossings on the Archimedean spiral (OEIS A401498)

Formalization by OpenAI Codex at Anand Kulkarni's request, 16 December 2026.
The theorem is about every natural index, including zero. The planar graph
counting corollary and the finite A401600 certificates are separate.
-/

open Polynomial
namespace SpiralCircles
noncomputable section

set_option maxHeartbeats 1500000

abbrev Point := ℝ × ℝ

def center (t : ℝ) (a : ℕ) : Point :=
  (a * Real.cos (a * t), a * Real.sin (a * t))

def dist2 (p q : Point) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

def d (t : ℝ) (a b : ℕ) := dist2 (center t a) (center t b)

def rad2 (t : ℝ) (a : ℕ) := d t a (a + 1)

def OnCircle (t : ℝ) (a : ℕ) (q : Point) : Prop :=
  dist2 (center t a) q = rad2 t a

/-- Determinant of the two radius vectors at q. -/
def cross (p r q : Point) : ℝ :=
  (p.1 - q.1) * (r.2 - q.2) - (p.2 - q.2) * (r.1 - q.1)

/-- Every common point has independent radii, and no point lies on three circles. -/
def Simple (t : ℝ) : Prop :=
  (∀ (a b : ℕ) (q : Point), a ≠ b → OnCircle t a q → OnCircle t b q →
    cross (center t a) (center t b) q ≠ 0) ∧
  (∀ (a b c : ℕ) (q : Point), a ≠ b → a ≠ c → b ≠ c →
    OnCircle t a q → OnCircle t b q → OnCircle t c q → False)

/- Hermite–Lindemann and the polynomial specialization argument. -/
theorem cos_trans {t : ℝ} (ht : IsAlgebraic ℚ t) (hn : t ≠ 0) :
    Transcendental ℚ (Real.cos t) := by
  intro hc
  have hs : IsAlgebraic ℚ (Real.sin t) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sin_sq]
    exact isAlgebraic_one.sub (hc.pow 2)
  have liftC {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℤ (x : ℂ) := by
    have hz : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hx
    simpa only [Complex.coe_algebraMap] using hz.algebraMap (A := ℂ)
  have hi := (Complex.isIntegral_I ℤ).isAlgebraic
  have he := Complex.transcendental_exp
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hn) Complex.I_ne_zero) ((liftC ht).mul hi)
  rw [Complex.exp_ofReal_mul_I] at he
  exact he ((liftC hc).add ((liftC hs).mul hi))

theorem specialize {t : ℝ} (ht : Transcendental ℚ (Real.cos t))
    (p : ℚ[X]) (h : aeval (Real.cos t) p = 0) (u : ℝ) : aeval (Real.cos u) p = 0 := by
  rw [transcendental_iff.mp ht p h, map_zero]

theorem distance_formula (t : ℝ) (a b : ℕ) : d t a b =
    (a : ℝ)^2 + (b : ℝ)^2 - 2 * a * b * Real.cos (a*t - b*t) := by
  simp only [d, center, dist2, Real.cos_sub]
  linear_combination (a : ℝ)^2 * Real.sin_sq_add_cos_sq (a*t) +
    (b : ℝ)^2 * Real.sin_sq_add_cos_sq (b*t)

def dPoly (a b : ℕ) : ℚ[X] :=
  (a : ℚ[X])^2 + (b : ℚ[X])^2 - 2 * a * b * Chebyshev.T ℚ ((a : ℤ) - b)

theorem eval_d (t : ℝ) (a b : ℕ) : aeval (Real.cos t) (dPoly a b) = d t a b := by
  rw [distance_formula]
  have two : aeval (Real.cos t) (2 : ℚ[X]) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  simp [dPoly, sub_mul, two]

/-- Twice the Gram entry, so the determinant formulas need no denominators. -/
def g (t : ℝ) (a b : ℕ) := rad2 t a + rad2 t b - d t a b

def gPoly (a b : ℕ) := dPoly a (a+1) + dPoly b (b+1) - dPoly a b

theorem eval_g (t : ℝ) (a b : ℕ) : aeval (Real.cos t) (gPoly a b) = g t a b := by
  simp only [gPoly, map_add, map_sub, eval_d, g, rad2]

def det2 {R : Type} [CommRing R] (x y u : R) := x * y - u^2

def det3 {R : Type} [CommRing R] (x y z u v w : R) :=
  x*y*z + 2*u*v*w - x*w^2 - y*v^2 - z*u^2

def pair (t : ℝ) (a b : ℕ) := det2 (g t a a) (g t b b) (g t a b)

def triple (t : ℝ) (a b c : ℕ) :=
  det3 (g t a a) (g t b b) (g t c c) (g t a b) (g t a c) (g t b c)

theorem pair_transfer {t : ℝ} (ht : Transcendental ℚ (Real.cos t))
    (a b : ℕ) (h : pair t a b = 0) (u : ℝ) : pair u a b = 0 := by
  let p := det2 (gPoly a a) (gPoly b b) (gPoly a b)
  have ev (x : ℝ) : aeval (Real.cos x) p = pair x a b := by
    simp only [p, pair, det2, map_mul, map_sub, map_pow, eval_g]
  rw [← ev, specialize ht p ((ev t).trans h)]

theorem triple_transfer {t : ℝ} (ht : Transcendental ℚ (Real.cos t))
    (a b c : ℕ) (h : triple t a b c = 0) (u : ℝ) : triple u a b c = 0 := by
  let p := det3 (gPoly a a) (gPoly b b) (gPoly c c) (gPoly a b) (gPoly a c) (gPoly b c)
  have ev (x : ℝ) : aeval (Real.cos x) p = triple x a b c := by
    have two : aeval (Real.cos x) (2 : ℚ[X]) = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    simp only [p, triple, det3, map_add, map_sub, map_mul, map_pow, eval_g, two]
  rw [← ev, specialize ht p ((ev t).trans h)]

/- At a common point the Gram entries are twice the radial dot products. -/
def dot2 (p r q : Point) := 2 * ((p.1-q.1)*(r.1-q.1) + (p.2-q.2)*(r.2-q.2))

theorem common {t : ℝ} {a b : ℕ} {q : Point} (ha : OnCircle t a q) (hb : OnCircle t b q) :
    g t a b = dot2 (center t a) (center t b) q := by
  unfold g
  rw [← ha, ← hb]
  unfold d dist2 dot2
  ring

theorem pair_common {t : ℝ} {a b : ℕ} {q : Point}
    (ha : OnCircle t a q) (hb : OnCircle t b q) :
    pair t a b = 4 * cross (center t a) (center t b) q ^ 2 := by
  unfold pair
  rw [common ha ha, common hb hb, common ha hb]
  unfold det2 cross dot2
  ring

theorem triple_common {t : ℝ} {a b c : ℕ} {q : Point}
    (ha : OnCircle t a q) (hb : OnCircle t b q) (hc : OnCircle t c q) :
    triple t a b c = 0 := by
  unfold triple
  rw [common ha ha, common hb hb, common hc hc, common ha hb, common ha hc, common hb hc]
  unfold det3 dot2
  ring

/- Specializing the step to zero eliminates all triples and almost all pairs. -/
theorem radius_formula (t : ℝ) (a : ℕ) :
    rad2 t a = 1 + 2 * (1 - Real.cos t) * a * (a + 1 : ℝ) := by
  rw [rad2, distance_formula]
  push_cast
  rw [show (a : ℝ)*t - (a+1 : ℝ)*t = -t by ring, Real.cos_neg]
  ring

theorem g_zero (a b : ℕ) : g 0 a b = 2 - ((a : ℝ) - b)^2 := by
  simp [g, radius_formula, distance_formula]
  ring

theorem triple_ne {t : ℝ} (ht : Transcendental ℚ (Real.cos t))
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : triple t a b c ≠ 0 := by
  intro h
  have hz := triple_transfer ht a b c h 0
  have fac : triple 0 a b c =
      -2 * ((a : ℝ) - b)^2 * ((a : ℝ) - c)^2 * ((b : ℝ) - c)^2 := by
    simp only [triple, det3, g_zero]
    ring
  rw [fac] at hz
  have ab : (a : ℝ) ≠ b := by exact_mod_cast hab
  have ac : (a : ℝ) ≠ c := by exact_mod_cast hac
  have bc : (b : ℝ) ≠ c := by exact_mod_cast hbc
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (sub_ne_zero.mpr ab))) (pow_ne_zero 2 (sub_ne_zero.mpr ac)))
    (pow_ne_zero 2 (sub_ne_zero.mpr bc)) hz

theorem gap_two {a b : ℕ} (hab : a < b) (h : pair 0 a b = 0) : b = a + 2 := by
  have fac : pair 0 a b =
      ((a : ℝ) - b)^2 * (2 + ((a : ℝ) - b)) * (2 - ((a : ℝ) - b)) := by
    simp only [pair, det2, g_zero]
    ring
  have ab : (a : ℝ) < b := by exact_mod_cast hab
  rw [fac] at h
  have gap : (b : ℝ) = a + 2 := by
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact False.elim (pow_ne_zero 2 (sub_ne_zero.mpr ab.ne) h3)
      · linarith
    · linarith
  exact_mod_cast gap

/-- The exceptional gap at zero is ruled out by the value at π. -/
theorem pair_pi (a : ℕ) : pair Real.pi a (a+2) ≠ 0 := by
  have off : d Real.pi a (a+2) = 4 := by
    rw [distance_formula]
    push_cast
    rw [show (a : ℝ)*Real.pi - (a+2 : ℝ)*Real.pi = -(2*Real.pi) by ring,
      Real.cos_neg, Real.cos_two_pi]
    ring
  have diag (k : ℕ) : d Real.pi k k = 0 := by simp [d, dist2]
  have fac : pair Real.pi a (a+2) = -192 * (a+1 : ℝ) * (a+2 : ℝ) := by
    simp only [pair, det2, g, diag, off, radius_formula, Real.cos_pi]
    push_cast
    ring
  rw [fac]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) (by positivity)

theorem ordered_crossing {t : ℝ} (ht : Transcendental ℚ (Real.cos t))
    {a b : ℕ} {q : Point} (hab : a < b) (ha : OnCircle t a q) (hb : OnCircle t b q) :
    cross (center t a) (center t b) q ≠ 0 := by
  intro h
  have hp : pair t a b = 0 := by rw [pair_common ha hb, h]; norm_num
  have ev := pair_transfer ht a b hp
  have hgap := gap_two hab (ev 0)
  subst b
  exact pair_pi a (ev Real.pi)

/-- Every nonzero real algebraic angular step gives only simple crossings. -/
theorem simple_crossings {t : ℝ} (ht : IsAlgebraic ℚ t) (hne : t ≠ 0) : Simple t := by
  have hc := cos_trans ht hne
  constructor
  · intro a b q hab ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact ordered_crossing hc h ha hb
    · rw [show cross (center t a) (center t b) q = -cross (center t b) (center t a) q by
        unfold cross; ring]
      exact neg_ne_zero.mpr (ordered_crossing hc h hb ha)
  · intro a b c q hab hac hbc ha hb he
    exact triple_ne hc hab hac hbc (triple_common ha hb he)

/-- Scott R. Shannon's unit-step question, for the full infinite family. -/
theorem A401498 : Simple 1 := simple_crossings isAlgebraic_one one_ne_zero

#print axioms simple_crossings
#print axioms A401498

end
end SpiralCircles
