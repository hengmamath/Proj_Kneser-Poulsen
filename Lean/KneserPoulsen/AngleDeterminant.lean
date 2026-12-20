module

public import KneserPoulsen.AngularStep

/-!
The spherical-coordinate Jacobian recurrence

Only the first two entries of the first column can be nonzero. Their
cofactors give cos² and sin² with the same sign.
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

def stepRows (p : (Fin n → ℝ) → Sphere n) (t : ℝ) (y : Fin n → ℝ) :=
  radialRows (suspend p (head t y)).val (angularVectors (suspend p) (head t y))

variable {p : (Fin n → ℝ) → Sphere n} (h : ContDiff ℝ ∞ (Subtype.val ∘ p))
    (t : ℝ) (y : Fin n → ℝ)
include h

theorem stepMinor_zero :
    (stepRows p t y).submatrix Fin.succ Fin.succ =
      radialRows (Real.cos t • (p y).val)
        (fun i => Real.sin t • angularVectors p y i) := by
  ext i j
  cases i using Fin.cases <;>
    simp only [stepRows, submatrix_apply, radialRows, of_apply, Fin.cons_succ, Fin.cons_zero,
      suspend_first h, suspend_succ h, prepend_succ]

theorem stepMinor_one :
    (stepRows p t y).submatrix (0 : Fin (n+1)).succ.succAbove Fin.succ =
      radialRows (Real.sin t • (p y).val)
        (fun i => Real.sin t • angularVectors p y i) := by
  ext i j
  cases i using Fin.cases with
  | zero => simp [stepRows, radialRows, suspend_head, latitude]
  | succ i =>
    rw [submatrix_apply, Fin.succ_succAbove_succ, Fin.zero_succAbove]
    simp only [stepRows, radialRows, of_apply, Fin.cons_succ, suspend_succ h, prepend_succ]

theorem step_zero (i : Fin n) : stepRows p t y i.succ.succ 0 = 0 := by
  simp only [stepRows, radialRows, of_apply, Fin.cons_succ, suspend_succ h, prepend_zero]

theorem suspend_jacobian :
    roundJacobian (suspend p) (head t y) = Real.sin t ^ n * roundJacobian p y := by
  have h₀ : stepRows p t y 0 0 = Real.cos t := by
    simp [stepRows, radialRows, suspend_head, latitude]
  have h₁ : stepRows p t y (0 : Fin (n+1)).succ 0 = -Real.sin t := by
    simp only [stepRows, radialRows, of_apply, Fin.cons_succ, suspend_first h, prepend_zero]
  change (stepRows p t y).det = _
  rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [step_zero h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h₀, h₁,
    Fin.val_succ, Fin.val_zero, Fin.succAbove_zero, stepMinor_zero h, stepMinor_one h,
    scaled_rows_det, roundJacobian]
  linear_combination (Real.sin t ^ n * (radialRows (p y).val (angularVectors p y)).det) *
    Real.cos_sq_add_sin_sq t

end Stokes
end KneserPoulsen
