module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-!
# Closed holomorphic top forms in real coordinates

The pullback in the manuscript has complex values and real parameters.
Restricting scalars on the alternating map commutes with the exterior
derivative of a complex differentiable form.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {m : ℕ}

theorem holomorphic_closed {Ω : (Fin m → ℂ) → (Fin m → ℂ) [⋀^Fin m]→L[ℂ] ℂ}
    {z : Fin m → ℂ} (h : DifferentiableAt ℂ Ω z) :
    extDeriv (fun y => (Ω y).restrictScalars ℝ) z = 0 := by
  have hd : DifferentiableAt ℝ (fun y => (Ω y).restrictScalars ℝ) z :=
    (ContinuousAlternatingMap.restrictScalarsLI (𝕜 := ℂ) (E := Fin m → ℂ)
      (F := ℂ) (ι := Fin m) ℝ).toContinuousLinearMap.differentiableAt.comp z
      (h.restrictScalars ℝ)
  ext1 v
  have hv : extDeriv Ω z v = 0 := by
    apply (extDeriv Ω z).toAlternatingMap.map_linearDependent
    intro he
    have h' := he.fintype_card_le_finrank
    simp at h'
  rw [extDeriv_apply h] at hv
  rw [extDeriv_apply hd]
  refine Eq.trans (Finset.sum_congr rfl ?_) hv
  intro i _
  have hi : DifferentiableAt ℂ (fun y => Ω y (i.removeNth v)) z :=
    h.continuousAlternatingMap_apply (g := fun j _ => i.removeNth v j) (fun _ => differentiableAt_const _)
  simp only [ContinuousAlternatingMap.coe_restrictScalars, hi.fderiv_restrictScalars ℝ]
  simp

def determinant (m : ℕ) : (Fin m → ℂ) [⋀^Fin m]→L[ℂ] ℂ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := by
    change Continuous (fun v : Fin m → Fin m → ℂ => (Matrix.of v).det)
    apply Continuous.matrix_det
    fun_prop

theorem determinant_apply (v : Fin m → Fin m → ℂ) :
    determinant m v = (Matrix.of v).det := rfl

end Stokes
end KneserPoulsen
