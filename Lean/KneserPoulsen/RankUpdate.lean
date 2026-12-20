module

public import KneserPoulsen.Sectors
public import KneserPoulsen.Hyperbolic
public import KneserPoulsen.SmoothSupport
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Rank-one determinant identities

Every determinant is the one on the underlying real endomorphism.
The formulas apply at singular endomorphisms too.
-/

@[expose] public section
noncomputable section
open Set Filter Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

namespace Radial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem det_rank_one (φ : E →L[ℝ] ℝ) (x : E) :
    (ContinuousLinearMap.id ℝ E + φ.smulRight x).det = 1 + φ x := by
  let b := Module.finBasis ℝ E
  let a := fun i => b.repr x i
  let d := fun i => φ (b i)
  have h : LinearMap.toMatrix b b (φ.smulRight x).toLinearMap =
      replicateCol Unit a * replicateRow Unit d := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mul_apply, Fintype.sum_unique,
      replicateCol_apply, replicateRow_apply]
    simp [a, d, mul_comm]
  have he : d ⬝ᵥ a = φ x := by
    have hv := congrArg φ (b.sum_repr x)
    simpa only [map_sum, map_smul, smul_eq_mul, dotProduct, a, d, mul_comm] using hv
  change LinearMap.det (LinearMap.id + (φ.smulRight x).toLinearMap) = _
  rw [← LinearMap.det_toMatrix b, _root_.map_add, LinearMap.toMatrix_id, h,
    det_one_add_replicateCol_mul_replicateRow, he]

omit [FiniteDimensional ℝ E] in
theorem det_comp (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det := by
  change LinearMap.det (A.toLinearMap * B.toLinearMap) = _
  exact map_mul _ _ _

omit [FiniteDimensional ℝ E] in
theorem det_smul (r : ℝ) (A : E →L[ℝ] E) :
    (r • A).det = r ^ Module.finrank ℝ E * A.det :=
  LinearMap.det_smul _ A.toLinearMap

theorem det_add_image (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) (x : E) :
    (A + φ.smulRight (A x)).det = A.det * (1 + φ x) := by
  have h : A + φ.smulRight (A x) = A.comp (ContinuousLinearMap.id ℝ E + φ.smulRight x) := by
    ext v
    simp
  rw [h, Radial.det_comp, det_rank_one]

theorem det_add_precomp (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) (x : E) :
    (A + (φ.comp A).smulRight x).det = (1 + φ x) * A.det := by
  have h : A + (φ.comp A).smulRight x = (ContinuousLinearMap.id ℝ E + φ.smulRight x).comp A := by
    ext v
    simp
  rw [h, Radial.det_comp, det_rank_one]

end Radial
end KneserPoulsen
