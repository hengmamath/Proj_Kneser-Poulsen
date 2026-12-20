module

public import KneserPoulsen.AnnularControl
public import KneserPoulsen.ConvexSmoothing

/-!
Writing a positive control as a sum of ambient directional second derivatives.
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

variable {a t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

def controlVectors (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Space (n+1) :=
  ∑ j, M i j • D.v j

theorem controlVectors_tangent (hh : ‖θ‖ = 1) (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ⟪θ,D.controlVectors M i⟫ = 0 := by
  simp only [controlVectors,inner_sum,real_inner_smul_right,D.tangent hh,mul_zero,Finset.sum_const_zero]

theorem rows_controlVectors (hu : StrictSupport u) (hh : ‖θ‖ = 1) (M : Matrix (Fin n) (Fin n) ℝ) :
    D.rows (D.controlVectors M) = M := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hh.symm)
  ext i j
  change g u θ (∑ k, M i k • D.v k) (D.v j) = M i j
  have he : g u θ (∑ k, M i k • D.v k) (D.v j) = ∑ k, M i k * g u θ (D.v k) (D.v j) := by
    simp only [g,map_sum,map_smul,sum_inner,real_inner_smul_left,smul_eq_mul,Finset.sum_mul,
      ← Finset.sum_sub_distrib,mul_sub,mul_assoc]
  rw [he]
  simp [D.orthonormal hu hn]

theorem controlVectors_rows (hu : StrictSupport u) (hh : ‖θ‖ = 1) (hv : ∀ i, ⟪θ,V i⟫ = 0) :
    D.controlVectors (D.rows V) = V :=
  funext fun i => (D.v_expansion hu hh (hv i)).symm

theorem trace_quadratic (M : Matrix (Fin n) (Fin n) ℝ) (Z : Space (n+1) →L[ℝ] Space (n+1)) :
    (Mᴴ * M * D.tangentMatrix Z).trace = ∑ i, ⟪Z (D.controlVectors M i),D.controlVectors M i⟫ := by
  rw [← trace_mul_cycle M (D.tangentMatrix Z) Mᴴ, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diag_apply,Matrix.mul_apply,conjTranspose_apply,star_trivial,tangentMatrix,of_apply,
    Finset.sum_mul,controlVectors,map_sum,map_smul,sum_inner,real_inner_smul_left,inner_sum,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem sqrt_control (hC : C ∈ controls n) : (CFC.sqrt C)ᴴ * CFC.sqrt C = C := by
  rw [(CFC.sqrt_nonneg C).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self C hC.1.nonneg]

theorem control_directions (hC : C ∈ controls n) (Z : Space (n+1) →L[ℝ] Space (n+1)) :
    (C * D.tangentMatrix Z).trace =
      ∑ i, ⟪Z (D.controlVectors (CFC.sqrt C) i),D.controlVectors (CFC.sqrt C) i⟫ := by
  rw [← D.trace_quadratic,sqrt_control hC]

end Frame
end StrictSupport
end KneserPoulsen
