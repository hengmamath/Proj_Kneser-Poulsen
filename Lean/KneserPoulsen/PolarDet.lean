module

public import KneserPoulsen.PolarCone

/-!
The full Jacobian of the radial change of variables

The first column is the unit point and the other columns are its
angular derivatives multiplied by the radius.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory WithLp
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace Stokes

open scoped Real

namespace PolarBox

variable (P : PolarBox n)

theorem radial_derivative (r : ℝ) (y : Fin n → ℝ) :
    fderiv ℝ P.cone (head r y) (basisVector 0) = (P.point y).val.ofLp := by
  have h := directional (P.cone_smooth.differentiable (by simp) (head r y)) (basisVector 0)
  simp only [head_increment, P.cone_head] at h
  have ht := ((hasDerivAt_id' (0:ℝ)).const_add r).smul_const (P.point y).val.ofLp
  simpa only [one_smul] using h.unique ht

theorem angular_derivative (r : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ P.cone (head r y) (basisVector i.succ) =
      r • (angularVectors P.point y i).ofLp := by
  have h := directional (P.cone_smooth.differentiable (by simp) (head r y)) (basisVector i.succ)
  simp only [head_translate, P.cone_head] at h
  let T := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)
  have hd := T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (directional (P.smooth.differentiable (by simp) y) (basisVector i))
  exact h.unique (hd.const_smul r)

theorem cone_matrix (r : ℝ) (y : Fin n → ℝ) :
    (LinearMap.toMatrix' (fderiv ℝ P.cone (head r y)).toLinearMap)ᵀ =
      radialRows (P.point y).val (fun i => r • angularVectors P.point y i) := by
  ext i j
  rw [transpose_apply, LinearMap.toMatrix'_apply]
  change fderiv ℝ P.cone (head r y) (basisVector i) j = _
  cases i using Fin.cases with
  | zero => rw [P.radial_derivative]; simp [radialRows]
  | succ i => rw [P.angular_derivative]; simp [radialRows]

theorem cone_det (r : ℝ) (y : Fin n → ℝ) :
    (fderiv ℝ P.cone (head r y)).det = r ^ n * roundJacobian P.point y := by
  have he := congrArg Matrix.det (P.cone_matrix r y)
  rw [det_transpose, LinearMap.det_toMatrix'] at he
  change LinearMap.det _ = _
  rw [he, radialRows_det _ (angularVectors P.point y) _ (r • (1 : Matrix (Fin n) (Fin n) ℝ))
    (by intro i; simp [Matrix.one_apply]), Matrix.det_smul, det_one, Fintype.card_fin, mul_one]
  rfl

theorem cone_abs_det {r : ℝ} {y : Fin n → ℝ} (hr : 0 < r) (hy : y ∈ openBox P.a P.b) :
    |(fderiv ℝ P.cone (head r y)).det| = r ^ n * roundJacobian P.point y := by
  rw [P.cone_det, abs_of_nonneg (mul_nonneg (pow_pos hr _).le (P.nonneg y hy))]

end PolarBox
end Stokes
end KneserPoulsen
