module

public import KneserPoulsen.SupportContact
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
§3.1. Symmetry and positivity of the differential of the contact point

The radial derivative is zero. In tangent directions the derivative is
bounded below by the positive constant in the convexity assumption.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} (hu : StrictSupport u) {θ y : E}

include hu

theorem diff_gradient (hθ : θ ≠ 0) : DifferentiableAt ℝ (gradient u) θ :=
  (hu.smooth_gradient hθ).differentiableAt (by simp)

theorem derivative_contact (hθ : θ ≠ 0) (v w : E) :
    ⟪fderiv ℝ (gradient u) θ v, w⟫ = fderiv ℝ (fderiv ℝ u) θ v w := by
  let T : E →L[ℝ] StrongDual ℝ E := innerSL ℝ (E := E)
  have hd := T.hasFDerivAt.comp θ (hu.diff_gradient hθ).hasFDerivAt
  have he : T ∘ gradient u = fderiv ℝ u := funext fun _ => toDual_gradient
  rw [he] at hd
  rw [hd.fderiv]
  rfl

theorem symmetric (hθ : θ ≠ 0) (v w : E) :
    ⟪fderiv ℝ (gradient u) θ v, w⟫ = ⟪fderiv ℝ (gradient u) θ w, v⟫ := by
  rw [hu.derivative_contact hθ, hu.derivative_contact hθ]
  exact (hu.smooth _ hθ).isSymmSndFDerivAt (by simp) v w

theorem radial_zero (hθ : θ ≠ 0) : fderiv ℝ (gradient u) θ θ = 0 :=
  hu.gradient_zero.euler (hu.diff_gradient hθ)

theorem tangent (hθ : θ ≠ 0) (v : E) : ⟪θ, fderiv ℝ (gradient u) θ v⟫ = 0 := by
  rw [real_inner_comm, hu.symmetric hθ, hu.radial_zero hθ, inner_zero_left]

theorem monotone_gradient {η : ℝ}
    (hc : ConvexOn ℝ univ (fun x => u x - η * ‖x‖)) (hθ : θ ≠ 0) (hy : y ≠ 0) :
    η * ⟪normalize y - normalize θ, y - θ⟫ ≤ ⟪gradient u y - gradient u θ, y - θ⟫ := by
  have he (x : E) (hx : x ≠ 0) : ⟪normalize x, x⟫ = ‖x‖ := by
    rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hx)]
  simp only [inner_sub_left, inner_sub_right, he θ hθ, he y hy, hu.contact hθ, hu.contact hy]
  linarith [hu.support_estimate hc hθ y, hu.support_estimate hc hy θ]

theorem curvature_lower {η : ℝ}
    (hc : ConvexOn ℝ univ (fun x => u x - η * ‖x‖)) (hθ : ‖θ‖ = 1) {v : E} (ht : ⟪θ, v⟫ = 0) :
    η * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient u) θ v, v⟫ := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have hd := (Stokes.directional (hu.diff_gradient hn) v).tendsto_slope_zero_right
  have hm : Tendsto (fun t : ℝ => θ + t • v) (𝓝[>] 0) (𝓝 θ) := by
    simpa using! (continuous_const.add (continuous_id.smul (continuous_const (y := v))) :
      Continuous (fun t : ℝ => θ + t • v)).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have hl : Tendsto (fun t : ℝ => η * ‖v‖ ^ 2 / ‖θ + t • v‖) (𝓝[>] 0) (𝓝 (η * ‖v‖ ^ 2)) := by
    simpa only [hθ, div_one] using!
      (tendsto_const_nhds (x := η * ‖v‖ ^ 2)).div hm.norm (norm_ne_zero_iff.mpr hn)
  apply le_of_tendsto_of_tendsto hl (hd.inner tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin, hm.eventually (eventually_ne_nhds hn)] with t h hne
  change 0 < t at h
  have hi := hu.monotone_gradient hc hn hne
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_smul_right,
    inner_sub_left, normalize_eq_self_of_norm_eq_one hθ, ht, sub_zero, NormedSpace.normalize,
    real_inner_smul_left, inner_add_left, ht, zero_add, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hi
  simp only [zero_add, zero_smul, add_zero, real_inner_smul_left]
  rw [le_inv_mul_iff₀ h]
  apply le_of_mul_le_mul_left _ h
  convert hi using 1
  ring

theorem curvature_pos (hθ : ‖θ‖ = 1) {v : E} (ht : ⟪θ, v⟫ = 0) (hv : v ≠ 0) :
    0 < ⟪fderiv ℝ (gradient u) θ v, v⟫ := by
  obtain ⟨η,hη,hc⟩ := hu.convex
  exact (mul_pos hη (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hu.curvature_lower hc hθ ht)

end StrictSupport
end KneserPoulsen
