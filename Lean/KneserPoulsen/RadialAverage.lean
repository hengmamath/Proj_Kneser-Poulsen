module

public import KneserPoulsen.RadialKernel
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.2. Convexity after radial smoothing

We first average with radius r, then let r = ‖x‖. Evenness means that
the average of any convex function is nondecreasing for nonnegative radii.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric

namespace KneserPoulsen.RadialKernel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {η : ℝ} (φ : RadialKernel E η) {f : E → ℝ}

theorem average_convex (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (x z : E) (r s : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    φ.average f (a • x + b • z) (a * r + b * s) ≤
      a * φ.average f x r + b * φ.average f z s := by
  unfold average
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((φ.integrable_average hf x r).const_mul a)
      ((φ.integrable_average hf z s).const_mul b)]
  apply integral_mono (φ.integrable_average hf _ _)
    (((φ.integrable_average hf x r).const_mul a).add ((φ.integrable_average hf z s).const_mul b))
  intro y
  have h := hc.2 (mem_univ (x - r • y)) (mem_univ (z - s • y)) ha hb hab
  have he : a • (x - r • y) + b • (z - s • y) =
      a • x + b • z - (a * r + b * s) • y := by module
  rw [he, smul_eq_mul, smul_eq_mul] at h
  dsimp only [Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left h (φ.nonneg y)).trans_eq (by ring)

theorem average_mono (hf : Continuous f) (hc : ConvexOn ℝ univ f)
    (x : E) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    φ.average f x r ≤ φ.average f x s := by
  obtain rfl | hs := (hr.trans hrs).eq_or_lt
  · rw [le_antisymm hrs hr]
  let a := (s + r) / (2 * s)
  let b := (s - r) / (2 * s)
  have ha : 0 ≤ a := div_nonneg (add_nonneg hs.le hr) (by positivity)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hrs) (by positivity)
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have he : a * s + b * -s = r := by unfold a b; field_simp; ring
  have h := φ.average_convex hf hc x x s (-s) ha hb hab
  rwa [← add_smul, hab, one_smul, he, φ.average_neg, ← add_mul, hab, one_mul] at h

theorem le_average (hf : Continuous f) (hc : ConvexOn ℝ univ f) (x : E)
    {r : ℝ} (hr : 0 ≤ r) : f x ≤ φ.average f x r :=
  (φ.average_zero f x).symm.trans_le (φ.average_mono hf hc x le_rfl hr)

theorem convexOn_radial_average (hf : Continuous f) (hc : ConvexOn ℝ univ f) :
    ConvexOn ℝ univ (fun x => φ.average f x ‖x‖) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ a b ha hb hab
  have h : ‖a • x + b • z‖ ≤ a * ‖x‖ + b * ‖z‖ := by
    simpa only [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb] using
      norm_add_le (a • x) (b • z)
  exact (φ.average_mono hf hc _ (norm_nonneg _) h).trans (φ.average_convex hf hc x z _ _ ha hb hab)

theorem average_smul (h : ∀ {t : ℝ}, 0 ≤ t → ∀ x, f (t • x) = t * f x)
    {t : ℝ} (ht : 0 ≤ t) (x : E) (r : ℝ) :
    φ.average f (t • x) (t * r) = t * φ.average f x r := by
  unfold average
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  rw [← smul_smul, ← smul_sub, h ht, mul_left_comm]

theorem average_congr {g : E → ℝ} {x : E} {r : ℝ}
    (h : ∀ y, ‖y‖ < η → f (x - r • y) = g (x - r • y)) :
    φ.average f x r = φ.average g x r := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  by_cases hy : φ.density y = 0
  · rw [hy, zero_mul, zero_mul]
  rw [h y (φ.small y hy)]

theorem average_le_average {g : E → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) (x : E) (r : ℝ) :
    φ.average f x r ≤ φ.average g x r :=
  integral_mono (φ.integrable_average hf x r) (φ.integrable_average hg x r)
    fun y => mul_le_mul_of_nonneg_left (h _) (φ.nonneg y)

theorem average_error (h : LipschitzWith 1 f) (x : E) :
    |φ.average f x 1 - f x| ≤ η := by
  have hi := φ.integrable_average h.continuous x 1
  have hj := φ.integrable.mul_const (f x)
  have he : f x = ∫ y, φ.density y * f x := by rw [integral_mul_const, φ.mass, one_mul]
  unfold average
  conv_lhs => rhs; rhs; rw [he]
  rw [← integral_sub hi hj, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (φ.integrable.mul_const η) ?_).trans ?_
  · apply Filter.Eventually.of_forall
    intro y
    by_cases hy : φ.density y = 0
    · simp [hy]
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg y),
      ← dist_eq_norm_sub]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg y)
    have hd := h.dist_le_mul (x - (1 : ℝ) • y) x
    rw [NNReal.coe_one, one_mul, one_smul, dist_eq_norm_sub (x - y), sub_right_comm,
      sub_self, zero_sub, norm_neg] at hd
    simpa only [one_smul] using hd.trans (φ.small y hy).le
  · rw [integral_mul_const, φ.mass, one_mul]

end KneserPoulsen.RadialKernel
