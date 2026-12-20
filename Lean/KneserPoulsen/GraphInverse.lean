module

public import KneserPoulsen.GraphFrame

/-!
Schur complement of the ambient graph matrix on its regular locus.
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
variable {δ ε : ℝ} {A B : Space (n+1) →L[ℝ] Space (n+1)}

def inverseHessian (δ : ℝ) (B : Space (n+1) →L[ℝ] Space (n+1)) :=
  δ⁻¹ • (B - ContinuousLinearMap.id ℝ _)

theorem ambientMatrix_inverse (hr : ∀ x, A (B x) = x) :
    ambientMatrix e A * ambientMatrix e B = 1 := by
  have he : A.toLinearMap.comp B.toLinearMap = LinearMap.id := LinearMap.ext hr
  rw [ambientMatrix,ambientMatrix,← LinearMap.toMatrix_comp,he,LinearMap.toMatrix_id]

theorem inverse_compression (hu : StrictSupport u) (hh : ‖θ‖ = 1) (hδ : 0 < δ)
    (B : Space (n+1) →L[ℝ] Space (n+1)) :
    (D.graphColumns e δ)ᴴ * ambientMatrix e B * D.graphColumns e δ =
      D.frameᴴ * ((δ * r u θ)⁻¹ • D.tangentMatrix B) * D.frame := by
  have hr := hu.r_pos (norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm))
  rw [graphColumns,conjTranspose_smul,star_trivial,conjTranspose_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,Real.sq_sqrt (mul_pos hδ hr).le,
    ← D.compression e B,Matrix.mul_smul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

theorem inverse_form (a : ℝ) (q : Space (n+1)) (δ : ℝ)
    (B : Space (n+1) →L[ℝ] Space (n+1)) :
    D.sliceForm a q ((-δ⁻¹) • .id ℝ _) + (δ * r u θ)⁻¹ • D.tangentMatrix B =
      D.sliceForm a q (inverseHessian δ B) := by
  ext i j
  simp only [sliceForm, inverseHessian, Matrix.add_apply, Matrix.smul_apply, tangentMatrix,
    of_apply, _root_.smul_apply, _root_.sub_apply, real_inner_smul_left, inner_sub_left,
    smul_eq_mul, _root_.mul_inv_rev]
  ring

theorem graphBase_add (hu : StrictSupport u) (hh : ‖θ‖ = 1) (hδ : 0 < δ)
    (a : ℝ) (q : Space (n+1)) (t : ℝ)
    (B : Space (n+1) →L[ℝ] Space (n+1)) :
    D.graphBase a q δ t + (D.graphColumns e δ)ᴴ * ambientMatrix e B * D.graphColumns e δ =
      D.frameᴴ * (D.sliceForm a q (inverseHessian δ B) +
        t • (1 : Matrix (Fin n) (Fin n) ℝ)) * D.frame := by
  rw [D.inverse_compression e hu hh hδ,graphBase,← Matrix.add_mul,← Matrix.mul_add,
    add_right_comm,D.inverse_form]

theorem graphValue_eq (hu : StrictSupport u) (hh : ‖θ‖ = 1) (hδ : 0 < δ)
    (a : ℝ) (q : Space (n+1)) (t ε : ℝ)
    (hr : ∀ x, A (B x) = x) (hs : ∀ v w, ⟪B v,w⟫ = ⟪B w,v⟫) :
    D.graphValue e a q δ t ε A =
      A.det * (jetDensity D.frame (massConstant n * D.second.det)
        (relaxJet (D.sliceJet a q (inverseHessian δ B)) t) - ε) := by
  have hi := ambientMatrix_inverse e hr
  have hm := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hi)
  have hd : (ambientMatrix e A).det = A.det := LinearMap.det_toMatrix e.toBasis _
  have hz (v w) : ⟪inverseHessian δ B v,w⟫ = ⟪inverseHessian δ B w,v⟫ := by
    simp only [inverseHessian,_root_.smul_apply,_root_.sub_apply,ContinuousLinearMap.id_apply,
      real_inner_smul_left, inner_sub_left]
    rw [hs,real_inner_comm v w]
  rw [graphValue,GraphPolynomial.density_eq hm,hd,Matrix.inv_eq_right_inv hi,
    D.graphBase_add e hu hh hδ,← D.sliceJet_matrix hu hh a q t hz]
  rfl

end Frame
end StrictSupport
end KneserPoulsen
