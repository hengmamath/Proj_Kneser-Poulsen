module

public import KneserPoulsen.LocalMaximum

/-!
§6. Strict admissibility and the full shifted characteristic test are frame independent.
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

include hu hh

theorem relaxed_matrix {F : Space (n+1) → ℝ} (hf : SmoothOne F) (t : ℝ) :
    (jetMatrix D.frame (relaxJet (D.jet F) t)).val =
      D.frameᴴ * (D.heightForm F + t • 1) * D.frame := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  rw [jetMatrix_val, ← D.hessian_eq hu hn hf]
  change D.frameᴴ * ((D.jet F).2.val + t • 1 + (D.jet F).1 0 • 1) * D.frame = _
  rw [add_right_comm]

theorem relaxed_conjugate {F : Space (n+1) → ℝ} (hf : SmoothOne F) (t : ℝ) :
    (jetMatrix D'.frame (relaxJet (D'.jet F) t)).val =
      (D.transition D')ᴴ * (jetMatrix D.frame (relaxJet (D.jet F) t)).val * D.transition D' := by
  rw [D'.relaxed_matrix hu hh hf, D.relaxed_matrix hu hh hf, D.congruence D' hu hh,
    D.change_form D', Matrix.mul_add (D.change D')ᴴ, Matrix.add_mul _ _ (D.change D'),
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, D.change_orthogonal D']

theorem strict_change {F : Space (n+1) → ℝ} (hf : SmoothOne F) {t ε : ℝ} (hε : 0 ≤ ε)
    (hγ : 0 < massConstant n * D.second.det)
    (hs : relaxJet (D.jet F) t ∈ strictJets D.frame (massConstant n * D.second.det) ε) :
    relaxJet (D'.jet F) t ∈ strictJets D'.frame (massConstant n * D'.second.det) ε := by
  rw [D'.second_det hu hh, ← D.second_det hu hh, strictJets_iff hγ hε]
  obtain ⟨ha,hb⟩ := (strictJets_iff hγ hε).mp hs
  have he : jetLength (relaxJet (D'.jet F) t).1 = jetLength (relaxJet (D.jet F) t).1 := by
    change jetLength (D'.first F) = jetLength (D.first F)
    rw [jetLength, D'.first_norm_eq D, jetLength]
  have hU := D.transition_orthogonal D' hu hh
  constructor
  · rw [mem_Γ_iff_no_positive_root le_rfl] at ha ⊢
    intro d hd
    have h := ha d hd
    rw [← matrixPolynomial_conjugate _ hU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.mp hU] at h
    simpa only [jetPair, he, D.relaxed_conjugate D' hu hh hf] using h
  simpa only [jetDensity, matrixForm, jetPair, he, D.relaxed_conjugate D' hu hh hf,
    matrixPolynomial_conjugate _ hU] using hb

end Frame
end StrictSupport
end KneserPoulsen
