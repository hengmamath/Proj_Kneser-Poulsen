module

public import KneserPoulsen.SupportCurvature

/-!
§3.1. Determinant on the tangent plane

Adjoining the identity in the unit normal direction lets us compute the
tangential determinant as a full determinant, without choosing a frame.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem Radial.det_ne_zero {A : E →L[ℝ] E} (h : ∀ x, A x = 0 → x = 0) : A.det ≠ 0 := by
  have hi : Function.Injective A.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
  let e := LinearEquiv.ofInjectiveEndo A.toLinearMap hi
  change LinearMap.det e.toLinearMap ≠ 0
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

theorem Radial.det_pos {A : E →L[ℝ] E} (h : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫) : 0 < A.det := by
  let B := fun t : ℝ => t • A + (1 - t) • ContinuousLinearMap.id ℝ E
  have hc : Continuous (fun t => (B t).det) := by
    apply ContinuousLinearMap.continuous_det.comp
    unfold B
    fun_prop
  have h₀ : (B 0).det = 1 := by
    simp only [B, zero_smul, sub_zero, one_smul, zero_add]
    exact LinearMap.det_id
  have h₁ : (B 1).det = A.det := by simp [B]
  by_contra! hn
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hc.continuousOn
    (show 0 ∈ Icc (B 1).det (B 0).det from ⟨h₁.trans_le hn, h₀.symm ▸ zero_le_one⟩)
  refine Radial.det_ne_zero (A := B t) ?_ he
  intro x hx
  by_contra hn
  have hp := h x hn
  have hy := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hz : 0 < ⟪B t x, x⟫ := by
    simp only [B, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases ht.1.eq_or_lt with rfl | ht'
    · simpa using hy
    exact add_pos_of_pos_of_nonneg (mul_pos ht' hp)
      (mul_nonneg (sub_nonneg.mpr ht.2) hy.le)
  simp [hx] at hz

namespace StrictSupport

variable {u : E → ℝ} (hu : StrictSupport u) {θ : E}

/-- The restriction to the tangent plane is A. -/
def A (u : E → ℝ) (θ : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient u) θ + (innerSL ℝ θ).smulRight θ

theorem A_apply (u : E → ℝ) (θ v : E) :
    A u θ v = fderiv ℝ (gradient u) θ v + ⟪θ, v⟫ • θ := rfl

include hu

theorem A_normal (hθ : ‖θ‖ = 1) : A u θ θ = θ := by
  rw [A_apply, hu.radial_zero (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)),
    real_inner_self_eq_norm_sq, hθ, one_pow, one_smul, zero_add]

theorem A_inner (hθ : ‖θ‖ = 1) : (innerSL ℝ θ).comp (A u θ) = innerSL ℝ θ := by
  ext v
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, A_apply, inner_add_right,
    hu.tangent (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)), real_inner_smul_right,
    real_inner_self_eq_norm_sq, hθ, one_pow, mul_one, zero_add]
  rfl

theorem A_pos (hθ : ‖θ‖ = 1) (v : E) (hv : v ≠ 0) : 0 < ⟪A u θ v, v⟫ := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  let w := v - ⟪θ, v⟫ • θ
  have ht : ⟪θ, w⟫ = 0 := by
    simp [w, inner_sub_right, real_inner_smul_right, hθ]
  have he : ⟪A u θ v, v⟫ = ⟪fderiv ℝ (gradient u) θ w, w⟫ + ⟪θ, v⟫ ^ 2 := by
    simp only [w, A_apply, map_sub, map_smul, hu.radial_zero hn, smul_zero, sub_zero,
      inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      show ⟪fderiv ℝ (gradient u) θ v, θ⟫ = 0 by rw [real_inner_comm, hu.tangent hn]]
    ring
  rw [he]
  by_cases hw : w = 0
  · have h : ⟪θ, v⟫ ≠ 0 := fun h => hv (by simpa [w, h] using hw)
    simpa [hw] using sq_pos_of_ne_zero h
  exact add_pos_of_pos_of_nonneg (hu.curvature_pos hθ ht hw) (sq_nonneg _)

theorem det_A_pos (hθ : ‖θ‖ = 1) : 0 < (A u θ).det := Radial.det_pos (hu.A_pos hθ)

end StrictSupport
end KneserPoulsen
