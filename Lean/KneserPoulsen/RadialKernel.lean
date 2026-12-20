module

public import KneserPoulsen.MainTheorems
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.2. A radial Euclidean smoothing kernel

We use an ambient convolution in place of a convolution on the rotation group.
For a degree-one function the displacement radius at x will be proportional
to ‖x‖. Joint convexity in x and the radius, and evenness in the radius,
are what make this choice preserve convexity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Convolution InnerProductSpace

namespace KneserPoulsen

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A smooth radial probability density supported inside the closed ball of radius η. -/
structure RadialKernel (η : ℝ) where
  density : E → ℝ
  smooth : ContDiff ℝ ∞ density
  nonneg : ∀ y, 0 ≤ density y
  radial : ∀ x y, ‖x‖ = ‖y‖ → density x = density y
  small : ∀ y, density y ≠ 0 → ‖y‖ < η
  mass : ∫ y, density y = 1

namespace RadialKernel

variable {η : ℝ}

/-- Using a bump of the squared radius makes radiality explicit. -/
theorem exists_of_pos (hη : 0 < η) : Nonempty (RadialKernel E η) := by
  let φ : ContDiffBump (0 : ℝ) :=
    ⟨η ^ 2 / 2, η ^ 2, by positivity, half_lt_self (by positivity)⟩
  let k (y : E) := φ (‖y‖ ^ 2)
  have hs : ContDiff ℝ ∞ k := φ.contDiff.comp (contDiff_norm_sq ℝ)
  have hsmall : ∀ y, k y ≠ 0 → ‖y‖ < η := by
    intro y hy
    have h : ‖y‖ ^ 2 ∈ Function.support φ := hy
    rw [φ.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at h
    exact lt_of_pow_lt_pow_left₀ 2 hη.le h
  have hc : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) η) (fun y hy => by
      rw [mem_closedBall, dist_zero_right]
      exact (hsmall y hy).le)
  have hn : ∀ y, 0 ≤ k y := fun _ => φ.nonneg
  have hk : 0 < ∫ y, k y :=
    hs.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc hn
      (show k 0 ≠ 0 by simp [k, φ.one_of_mem_closedBall (mem_closedBall_self φ.rIn_pos.le)])
  refine ⟨fun y => k y / ∫ t, k t, hs.div_const _, fun y => div_nonneg (hn y) hk.le,
    ?_, ?_, ?_⟩
  · intro x y hxy
    simp only [k, hxy]
  · intro y hy
    exact hsmall y (fun h => hy (by rw [h, zero_div]))
  · rw [integral_div, div_self hk.ne']

variable {E} (φ : RadialKernel E η)

theorem compact : HasCompactSupport φ.density :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) η)
    (fun y hy => by
      rw [mem_closedBall, dist_zero_right]
      exact (φ.small y hy).le)

theorem integrable : Integrable φ.density :=
  φ.smooth.continuous.integrable_of_hasCompactSupport φ.compact

theorem integrable_mul {f : E → ℝ} (hf : Continuous f) :
    Integrable (fun y => φ.density y * f y) :=
  (φ.smooth.continuous.mul hf).integrable_of_hasCompactSupport
    (φ.compact.mul_right (f' := f))

/-- Smoothing with a variable radius. No factor involving the radius is needed
in the integration measure. -/
def average (f : E → ℝ) (x : E) (r : ℝ) : ℝ :=
  ∫ y, φ.density y * f (x - r • y)

theorem integrable_average {f : E → ℝ} (hf : Continuous f) (x : E) (r : ℝ) :
    Integrable (fun y => φ.density y * f (x - r • y)) :=
  φ.integrable_mul (hf.comp (continuous_const.sub (continuous_const.smul continuous_id)))

theorem average_zero (f : E → ℝ) (x : E) : φ.average f x 0 = f x := by
  simp only [average, zero_smul, sub_zero, integral_mul_const, φ.mass, one_mul]

theorem average_neg (f : E → ℝ) (x : E) (r : ℝ) :
    φ.average f x (-r) = φ.average f x r := by
  unfold average
  conv_rhs => rw [← integral_neg_eq_self]
  simp only [neg_smul, smul_neg, show ∀ y, φ.density (-y) = φ.density y from
    fun y => φ.radial _ _ (norm_neg y)]

theorem smooth_average_one {f : E → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (fun x => φ.average f x 1) := by
  have hs := φ.compact.contDiff_convolution_left (lsmul ℝ ℝ) φ.smooth
    (hf.locallyIntegrable (μ := volume))
  convert hs using 1
  ext x
  simp only [average, one_smul, convolution_lsmul, smul_eq_mul]

theorem average_norm_congr {x z : E} (hx : ‖x‖ = ‖z‖) :
    φ.average (‖·‖) x 1 = φ.average (‖·‖) z 1 := by
  let F := (ℝ ∙ (x - z))ᗮ.reflection
  have he : F x = z := Submodule.reflection_sub hx
  unfold average
  rw [← F.measurePreserving.integral_comp F.toMeasurableEquiv.measurableEmbedding
    (fun t => φ.density t * ‖z - (1 : ℝ) • t‖)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  rw [φ.radial (F t) t (F.norm_map _), one_smul, one_smul, ← he, ← map_sub, F.norm_map]

end RadialKernel
end KneserPoulsen
