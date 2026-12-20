module

public import KneserPoulsen.FrameDet

/-!
§3.1. The determinant of the second fundamental form

Computing in the full boosted frame gives the factor 1/R. The radial
row contributes 1/r². Removing it leaves the required determinant.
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

def second : Matrix (Fin n) (Fin n) ℝ := of fun i j => II u θ (D.v i) (D.v j)

def heightForm (F : Space (n+1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => W u F θ (D.v i) (D.v j)

variable (hu : StrictSupport u) (hθ : θ ≠ 0)
include hu hθ

theorem second_symm : D.second.IsSymm := by
  ext i j
  exact hu.II_symmetric hθ _ _

theorem heightForm_symm {F : Space (n+1) → ℝ} (hf : SmoothOne F) :
    (D.heightForm F).IsSymm := by
  ext i j
  exact hu.W_symmetric hθ hf _ _

theorem heightForm_ambient (w : Space (n+1)) :
    D.heightForm (ambient u w) = L u w θ • D.second := by
  ext i j
  exact hu.W_ambient hθ w _ _

theorem second_matrix :
    D.second = (r u θ / Real.sqrt (R u θ)) •
      (D.fullMatrix (radialColumn u θ)).submatrix Fin.succ Fin.succ := by
  ext i j
  rw [second, of_apply, hu.II_symmetric hθ, D.II_pair hu hθ, Matrix.smul_apply,
    smul_eq_mul, submatrix_apply, D.fullMatrix_apply, D.radialColumn_succ hu hθ]

omit hθ in
theorem minor_det (hh : ‖θ‖ = 1) :
    ((D.fullMatrix (radialColumn u θ)).submatrix Fin.succ Fin.succ).det =
      (r u θ / Real.sqrt (R u θ)) ^ 2 * (A u θ).det := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  have he := det_row_zero _ (D.radialColumn_first hu hn)
  rw [D.fullMatrix_det, radialColumn_det hu hh, D.radialColumn_corner hu hh, hu.κ_N hn] at he
  have hm := congrArg (fun t : ℝ => r u θ ^ 2 * t) he
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (hu.r_pos hn).ne')] at hm
  rw [← hm]
  ring

omit hθ in
theorem second_det (hh : ‖θ‖ = 1) : D.second.det = curvature u θ n := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  rw [D.second_matrix hu hn, Matrix.det_smul, Fintype.card_fin, D.minor_det hu hh,
    curvature, pow_add, mul_assoc]

omit hθ in
theorem second_pos (hh : ‖θ‖ = 1) : D.second.PosDef := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  suffices h : D.second.PosSemidef from h.posDef_iff_det_ne_zero.mpr
    (by rw [D.second_det hu hh]; exact (hu.curvature_positive hh n).ne')
  apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr (D.second_symm hu hn))
  intro x
  let v := ∑ i, x i • D.v i
  have ht : ⟪θ, v⟫ = 0 := by
    simp only [v, inner_sum, real_inner_smul_right, D.tangent hh, mul_zero, Finset.sum_const_zero]
  have hp : 0 ≤ II u θ v v := by
    by_cases he : v = 0
    · simp [he, II]
    exact (hu.II_pos hh ht he).le
  have he : star x ⬝ᵥ D.second *ᵥ x = II u θ v v := by
    simp only [dotProduct, mulVec, second, of_apply, Pi.star_apply, star_trivial,
      hu.II_formula hn, v, map_sum, map_smul, sum_inner, real_inner_smul_left, inner_sum,
      real_inner_smul_right, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hu.symmetric hn (D.v i) (D.v j)]
    ring
  rwa [he]

end Frame
end StrictSupport
end KneserPoulsen
