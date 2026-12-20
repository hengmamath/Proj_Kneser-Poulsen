module

public import KneserPoulsen.AmbientJet
public import KneserPoulsen.DensityInvariant

/-!
Tangent columns and compression of the ambient derivative in orthonormal ambientMatrix.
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

open scoped Matrix.Norms.L2Operator
open Garding
variable {a ρ t : ℝ} {q : Space (n+1)}
    {Z : Space (n+1) →L[ℝ] Space (n+1)}

variable (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))
    (D' : Frame u θ)

def columns := Matrix.of fun i j => ⟪e i,D.v j⟫

def ambientMatrix (Z : Space (n+1) →L[ℝ] Space (n+1)) :=
  LinearMap.toMatrix e.toBasis e.toBasis Z.toLinearMap

theorem change_columns : D'.columns e = D.columns e * D.change D' := by
  ext i j
  rw [columns,of_apply,D.change_v D' j,inner_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [real_inner_smul_right,mul_comm]
    rfl

theorem ambientMatrix_apply (Z : Space (n+1) →L[ℝ] Space (n+1)) (i j : Fin (n+1)) :
    ambientMatrix e Z i j = ⟪e i, Z (e j)⟫ := by
  rw [ambientMatrix,LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rfl

theorem applied_columns (Z : Space (n+1) →L[ℝ] Space (n+1)) (i : Fin (n+1)) (j : Fin n) :
    (ambientMatrix e Z * D.columns e) i j = ⟪e i,Z (D.v j)⟫ := by
  have he := congrArg (fun z => ⟪e i,Z z⟫) (e.sum_repr' (D.v j))
  simp only [map_sum,map_smul,inner_sum,real_inner_smul_right] at he
  rw [← he, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [ambientMatrix_apply, mul_comm]
    rfl

theorem compression (Z : Space (n+1) →L[ℝ] Space (n+1)) :
    (D.columns e)ᴴ * ambientMatrix e Z * D.columns e = D.tangentMatrix Z := by
  ext i j
  rw [Matrix.mul_assoc,Matrix.mul_apply,tangentMatrix, of_apply,
    real_inner_comm (D.v i),← e.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [D.applied_columns,conjTranspose_apply,star_trivial,columns,of_apply,real_inner_comm]

theorem change_tangent (Z : Space (n+1) →L[ℝ] Space (n+1)) :
    D'.tangentMatrix Z = (D.change D')ᴴ * D.tangentMatrix Z * D.change D' := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  rw [← D'.compression b,← D.compression b,D.change_columns b D',conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem change_slice (a : ℝ) (q : Space (n+1)) (Z : Space (n+1) →L[ℝ] Space (n+1)) (t : ℝ) :
    D'.sliceForm a q Z + t • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (D.change D')ᴴ * (D.sliceForm a q Z + t • (1 : Matrix (Fin n) (Fin n) ℝ)) * D.change D' := by
  simp only [sliceForm,offsetMatrix, D.change_tangent D', Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,D.change_orthogonal D']

end Frame
end StrictSupport
end KneserPoulsen
