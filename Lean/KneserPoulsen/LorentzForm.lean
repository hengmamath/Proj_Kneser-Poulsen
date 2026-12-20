module

public import KneserPoulsen.HolomorphicForm
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The weighted determinant form of Section 3.2

All pullbacks have real sources. The time coordinate is last and the
complex Lorentz product is bilinear.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

def lorentzSquare (z : Fin (n+2) → ℂ) : ℂ :=
  (∑ i : Fin (n+1), z i.castSucc ^ 2) - z (Fin.last (n+1)) ^ 2

def complexForm (z : Fin (n+2) → ℂ) : (Fin (n+2) → ℂ) [⋀^Fin (n+2)]→L[ℂ] ℂ :=
  ((1+lorentzSquare z)^(n+1))⁻¹ • determinant (n+2)

def realForm (z : Fin (n+2) → ℂ) : (Fin (n+2) → ℂ) [⋀^Fin (n+2)]→L[ℝ] ℂ :=
  (complexForm z).restrictScalars ℝ

theorem differentiable_complexForm {z : Fin (n+2) → ℂ} (hz : 1+lorentzSquare z ≠ 0) :
    DifferentiableAt ℂ complexForm z := by
  have h : DifferentiableAt ℂ lorentzSquare z := by unfold lorentzSquare; fun_prop
  have hp : DifferentiableAt ℂ (fun y => (1+lorentzSquare y)^(n+1)) z := by fun_prop
  exact (hp.inv (pow_ne_zero _ hz)).smul (differentiableAt_const _)

theorem differentiable_realForm {z : Fin (n+2) → ℂ} (hz : 1+lorentzSquare z ≠ 0) :
    DifferentiableAt ℝ realForm z :=
  (ContinuousAlternatingMap.restrictScalarsLI (𝕜 := ℂ) (E := Fin (n+2) → ℂ)
    (F := ℂ) (ι := Fin (n+2)) ℝ).toContinuousLinearMap.differentiableAt.comp z
    ((differentiable_complexForm hz).restrictScalars ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {ζ : E → Fin (n+2) → ℂ}

def pull (ζ : E → Fin (n+2) → ℂ) (x : E) : E [⋀^Fin (n+2)]→L[ℝ] ℂ :=
  (realForm (ζ x)).compContinuousLinearMap (fderiv ℝ ζ x)

theorem pull_apply (ζ : E → Fin (n+2) → ℂ) (x : E) (v : Fin (n+2) → E) :
    pull ζ x v = (Matrix.of (fun i => fderiv ℝ ζ x (v i))).det /
      (1+lorentzSquare (ζ x))^(n+1) := by
  rw [pull, ContinuousAlternatingMap.compContinuousLinearMap_apply, realForm, complexForm,
    ContinuousAlternatingMap.coe_restrictScalars, smul_apply,
    determinant_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

theorem differentiable_pull (hζ : ContDiffAt ℝ ∞ ζ x) (hz : 1+lorentzSquare (ζ x) ≠ 0) :
    DifferentiableAt ℝ (pull ζ) x :=
  ((differentiable_realForm hz).comp x (hζ.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap
    ((hζ.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)

theorem closed_pull (hζ : ContDiffAt ℝ ∞ ζ x) (hz : 1+lorentzSquare (ζ x) ≠ 0) :
    extDeriv (pull ζ) x = 0 := by
  have h : extDeriv realForm (ζ x) = 0 := holomorphic_closed (differentiable_complexForm hz)
  rw [show pull ζ = fun y => (realForm (ζ y)).compContinuousLinearMap (fderiv ℝ ζ y) from rfl,
    extDeriv_pullback (differentiable_realForm hz) hζ (by simp), h]
  rfl

end Stokes
end KneserPoulsen
