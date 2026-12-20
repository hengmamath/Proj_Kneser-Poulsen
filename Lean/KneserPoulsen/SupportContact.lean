module

public import KneserPoulsen.StrictSupport
public import KneserPoulsen.ChartBoundary
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
§3.1. The supporting plane and its unique point of contact

Convexity of u − η‖·‖ gives a quantitative supporting inequality directly
in the ambient vector space. It applies to the antipodal case too.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

theorem norm_derivative {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ (normalize x)) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  apply h.congr_fderiv
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, NormedSpace.normalize, real_inner_smul_left]
  ring

theorem norm_derivative_unit {x : E} (hx : ‖x‖ = 1) :
    HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ x) x := by
  simpa only [normalize_eq_self_of_norm_eq_one hx] using
    norm_derivative (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm))

theorem DegreeOne.fderiv_le {f : E → ℝ} {x : E} (hh : DegreeOne f)
    (hc : ConvexOn ℝ univ f) (hd : DifferentiableAt ℝ f x) (y : E) :
    fderiv ℝ f x y ≤ f y := by
  apply le_of_tendsto (Stokes.directional hd y).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have h := hc.2 (mem_univ x) (mem_univ (t • y)) (half_pos zero_lt_one).le
    (half_pos zero_lt_one).le (add_halves (1 : ℝ))
  rw [← smul_add, hh _ (half_pos zero_lt_one), hh _ ht] at h
  simp only [smul_eq_mul] at h
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_le_iff₀ ht]
  linarith

end Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} (hu : StrictSupport u) {θ y : E}

include hu

theorem support_estimate {η : ℝ}
    (hc : ConvexOn ℝ univ (fun x => u x - η * ‖x‖)) (hθ : θ ≠ 0) (v : E) :
    ⟪gradient u θ, v⟫ - η * ⟪normalize θ, v⟫ ≤ u v - η * ‖v‖ := by
  have hh : Radial.DegreeOne (fun x => u x - η * ‖x‖) := by
    intro t ht x
    dsimp only
    rw [hu.homogeneous _ ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    simp only [smul_eq_mul]
    ring
  have hd := (hu.diff hθ).hasFDerivAt.sub ((Radial.norm_derivative hθ).const_mul η)
  have h := hh.fderiv_le hc hd.differentiableAt v
  rw [inner_gradient_left]
  change (fderiv ℝ u θ - η • innerSL ℝ (normalize θ)) v ≤ _
  rw [← hd.fderiv]
  exact h

theorem support_gap (hθ : ‖θ‖ = 1) (hy : ‖y‖ = 1) (hne : θ ≠ y) :
    ⟪gradient u θ, y⟫ < u y := by
  obtain ⟨η, hη, hc⟩ := hu.convex
  have hi := hu.support_estimate hc (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)) y
  rw [normalize_eq_self_of_norm_eq_one hθ, hy] at hi
  have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_real, hθ, hy] at hn
  have hp : ⟪θ, y⟫ < 1 := by linarith
  linarith [mul_lt_mul_of_pos_left hp hη]

theorem supports (hθ : ‖θ‖ = 1) (hy : ‖y‖ = 1) : ⟪gradient u θ, y⟫ ≤ u y := by
  by_cases h : θ = y
  · subst y
    exact (hu.contact (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm))).le
  exact (hu.support_gap hθ hy h).le

theorem unique_contact {x : E} (hθ : ‖θ‖ = 1) (hc : ⟪x, θ⟫ = u θ)
    (hb : ∀ y : E, ‖y‖ = 1 → ⟪x, y⟫ ≤ u y) : x = gradient u θ := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have hm : IsLocalMin (u - (innerSL ℝ x : E → ℝ)) θ := by
    filter_upwards [eventually_ne_nhds hn] with y hy
    simp only [Pi.sub_apply, innerSL_apply_apply, hc, sub_self, sub_nonneg]
    have h := mul_le_mul_of_nonneg_left (hb _ (norm_normalize hy)) (norm_nonneg y)
    rwa [← real_inner_smul_right, ← smul_eq_mul, ← hu.homogeneous _ (norm_pos_iff.mpr hy),
      norm_smul_normalize] at h
  have hd := hm.hasFDerivAt_eq_zero ((hu.diff hn).hasFDerivAt.sub (innerSL ℝ x).hasFDerivAt)
  apply (toDual ℝ E).injective
  rw [toDual_gradient]
  exact (sub_eq_zero.mp hd).symm

end StrictSupport
end KneserPoulsen
