module

public import KneserPoulsen.FrameChange

/-!
§3.2. The density is independent of the pointwise frame

After normalization by the second form the two matrix arguments are
orthogonally conjugate. This requires no choice of eigenvectors.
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

open Garding

variable (D' : Frame u θ) (hu : StrictSupport u) (hh : ‖θ‖ = 1)

def transition : Matrix (Fin n) (Fin n) ℝ := D.frame⁻¹ * (D.change D' * D'.frame)

include hu hh

theorem transition_eq : D.frame * D.transition D' = D.change D' * D'.frame := by
  rw [transition, ← Matrix.mul_assoc,
    mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (D.frame_unit hu hh)), Matrix.one_mul]

theorem congruence (T : Matrix (Fin n) (Fin n) ℝ) :
    (D.transition D')ᴴ * (D.frameᴴ * T * D.frame) * D.transition D' =
      D'.frameᴴ * ((D.change D')ᴴ * T * D.change D') * D'.frame := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, D.transition_eq D' hu hh, Matrix.mul_assoc D.frameᴴ T,
    ← Matrix.mul_assoc (D.transition D')ᴴ D.frameᴴ, ← conjTranspose_mul,
    D.transition_eq D' hu hh, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem transition_orthogonal : D.transition D' * (D.transition D')ᴴ = 1 := by
  have he := D.congruence D' hu hh D.second
  rw [D.frame_eq hu hh, Matrix.mul_one, ← D.change_second D', D'.frame_eq hu hh] at he
  exact mul_eq_one_comm.mp he

theorem matrix_conjugate {F : Space (n+1) → ℝ} (hf : SmoothOne F) :
    (jetMatrix D'.frame (D'.jet F)).val =
      (D.transition D')ᴴ * (jetMatrix D.frame (D.jet F)).val * D.transition D' := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  rw [D'.jetMatrix_eq hu hn hf, D.jetMatrix_eq hu hn hf, D.congruence D' hu hh, D.change_form D']

theorem density_eq {F : Space (n+1) → ℝ} (hf : SmoothOne F) :
    jetDensity D'.frame (massConstant n * D'.second.det) (D'.jet F) =
      jetDensity D.frame (massConstant n * D.second.det) (D.jet F) := by
  have he : jetLength (D'.jet F).1 = jetLength (D.jet F).1 := by
    change jetLength (D'.first F) = jetLength (D.first F)
    rw [jetLength, D'.first_norm_eq D, jetLength]
  rw [jetDensity, jetDensity, D'.second_det hu hh, D.second_det hu hh]
  simp only [matrixForm, jetPair, he, D.matrix_conjugate D' hu hh hf,
    matrixPolynomial_conjugate _ (D.transition_orthogonal D' hu hh)]

end Frame
end StrictSupport
end KneserPoulsen
