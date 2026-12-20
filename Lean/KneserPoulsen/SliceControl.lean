module

public import KneserPoulsen.TangentControl

/-!
The spherical control inequality in an ambient slice, with the exact first-order correction.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t₀ t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

def threshold (ε t : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (q : Space (n+1)) :=
  r u θ * (φ D.frame (massConstant n * D.second.det) ε (D.sliceFirst a q) C - t +
    D.sliceFirst a q 0) - (C * D.offsetMatrix a q).trace

variable (hu : StrictSupport u) (hh : ‖θ‖ = 1) (hn : 2 ≤ n) (hε : 0 ≤ ε)

include hu hh

theorem slice_pairing (hC : C ∈ controls n) (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫)
    (a : ℝ) (q : Space (n+1)) :
    pairing C (D.sliceJet a q Z).2 =
      ((C * D.tangentMatrix Z).trace + (C * D.offsetMatrix a q).trace) / r u θ -
        D.sliceFirst a q 0 := by
  rw [sliceJet]
  dsimp only
  rw [map_sub,map_smul,pairing_identity hC,smul_eq_mul,mul_one,pairing_val,
    symmetrize_eq (D.sliceForm_symm hu hh a q hz),sliceForm,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.mul_add,Matrix.trace_add,smul_eq_mul,div_eq_inv_mul]

include hn in
theorem factor_pos : 0 < massConstant n * D.second.det :=
  mul_pos (massConstant_pos (by omega)) (D.second_pos hu hh).det_pos

include hn hε in
theorem slice_control (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫) :
    relaxJet (D.sliceJet a q Z) t ∈ admissibleJets D.frame (massConstant n * D.second.det) ε ↔
      ∀ C ∈ controls n, D.threshold ε t C a q ≤ (C * D.tangentMatrix Z).trace := by
  rw [relaxJet_control hn (D.frame_unit hu hh) (D.factor_pos hu hh hn) hε]
  refine forall_congr' fun C => forall_congr' fun hC => ?_
  rw [D.slice_pairing hu hh hC hz,le_sub_iff_add_le,
    le_div_iff₀ (hu.r_pos (norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm))),
    threshold,sub_le_iff_le_add,mul_comm (r u θ)]
  rfl

omit hu hh in
theorem threshold_pos_loss (hr : 0 < r u θ) (ht : t₀ < t)
    (C : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (q : Space (n+1)) :
    D.threshold ε t C a q < D.threshold ε t₀ C a q := by
  rw [threshold,threshold]
  linarith [mul_pos hr (sub_pos.mpr ht)]

end Frame
end StrictSupport
end KneserPoulsen
