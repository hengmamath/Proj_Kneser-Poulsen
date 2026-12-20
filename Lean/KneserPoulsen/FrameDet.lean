module

public import KneserPoulsen.TangentBasis

/-!
§3.1. Determinants in a moving spatial frame

A radial column may be supplied by any functional taking value one on θ.
Using dr/r makes its other entries vanish in this frame.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

def fullMatrix (B : Space (n+1) →L[ℝ] Space (n+1)) :=
  let M := boostLinear (N u θ)
  LinearMap.toMatrix D.basis.toBasis D.basis.toBasis (M.comp (B.comp M)).toLinearMap

theorem fullMatrix_apply (B : Space (n+1) →L[ℝ] Space (n+1)) (i j : Fin (n+1)) :
    D.fullMatrix B i j = ⟪B (D.q j), D.q i⟫ := by
  rw [fullMatrix, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← boostLinear_symmetric, real_inner_comm]
  rfl

theorem fullMatrix_det (B : Space (n+1) →L[ℝ] Space (n+1)) :
    (D.fullMatrix B).det = κ (N u θ) ^ 2 * B.det := by
  simp only [fullMatrix, LinearMap.det_toMatrix]
  change ((boostLinear (N u θ)).comp (B.comp (boostLinear (N u θ)))).det = _
  rw [Radial.det_comp, Radial.det_comp, det_boostLinear]
  ring

theorem det_row_zero (M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : ∀ j : Fin n, M 0 j.succ = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp [h]

def radialColumn (u : Space (n+1) → ℝ) (θ : Space (n+1)) :=
  fderiv ℝ (gradient u) θ + ((r u θ)⁻¹ • fderiv ℝ (r u) θ).smulRight θ

variable (hu : StrictSupport u) (hθ : θ ≠ 0)
include hu hθ

theorem r_radial : fderiv ℝ (r u) θ θ = r u θ :=
  hu.r_homogeneous.euler ((hu.r_smooth hθ).differentiableAt (by simp))

omit hθ in
theorem radialColumn_det (hh : ‖θ‖ = 1) :
    (radialColumn u θ).det = (A u θ).det := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  let φ := (r u θ)⁻¹ • fderiv ℝ (r u) θ - innerSL ℝ θ
  have he : radialColumn u θ = A u θ + φ.smulRight (A u θ θ) := by
    rw [hu.A_normal hh]
    ext v
    simp only [radialColumn, add_apply, ContinuousLinearMap.smulRight_apply, A_apply, φ,
      sub_apply, sub_smul, innerSL_apply_apply]
    abel
  rw [he, det_add_image]
  simp only [φ, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, r_radial hu hn, inv_mul_cancel₀ (hu.r_pos hn).ne', hh]
  ring

theorem radialColumn_zero : radialColumn u θ (D.q 0) = b u θ := by
  rw [D.q_zero hu hθ, b, map_smul]
  simp only [radialColumn, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, r_radial hu hθ, inv_mul_cancel₀ (hu.r_pos hθ).ne', hu.radial_zero hθ,
    zero_add, one_smul]

theorem radialColumn_succ (j : Fin n) :
    radialColumn u θ (D.q j.succ) = fderiv ℝ (gradient u) θ (D.q j.succ) := by
  simp only [radialColumn, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    D.r_q hu hθ, smul_zero, zero_smul, add_zero]

theorem radialColumn_first (j : Fin n) : D.fullMatrix (radialColumn u θ) 0 j.succ = 0 := by
  rw [D.fullMatrix_apply, D.radialColumn_succ hu hθ, D.q_zero hu hθ, b, real_inner_smul_right,
    real_inner_comm, hu.tangent hθ, mul_zero]

omit hθ in
theorem radialColumn_corner (hh : ‖θ‖ = 1) : D.fullMatrix (radialColumn u θ) 0 0 = (r u θ ^ 2)⁻¹ := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  rw [D.fullMatrix_apply, D.radialColumn_zero hu hn, D.q_zero hu hn, b,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hh]
  ring

end Frame
end StrictSupport
end KneserPoulsen
