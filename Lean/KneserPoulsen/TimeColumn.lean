module

public import KneserPoulsen.RadialMatrix

/-!
§3.1. Removing the time components in the determinant

Subtracting the scalar product with the contact point from the time
coordinate preserves the determinant and annihilates the spatial rows.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace Stokes

def shear (x : Space (n+1)) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  of (Fin.snoc (α := fun _ => Fin (n+2) → ℝ)
    (fun i => Fin.snoc (α := fun _ => ℝ) (fun j => if i = j then 1 else 0) (-x i))
    (Fin.snoc (α := fun _ => ℝ) 0 1))

theorem shear_det (x : Space (n+1)) : (shear x).det = 1 := by
  have he : (shear x).submatrix Fin.castSucc Fin.castSucc = 1 := by
    ext i j
    simp [shear, Matrix.one_apply]
  rw [det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc, Fin.succAbove_last, he]
  simp [shear, pow_add, ← mul_pow]

theorem shear_spatial (M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (x : Space (n+1))
    (i : Fin (n+2)) (j : Fin (n+1)) : (M * shear x) i j.castSucc = M i j.castSucc := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [shear]

theorem shear_time (V : Fin (n+2) → Space (n+1) × ℝ) (x : Space (n+1)) (i : Fin (n+2)) :
    ((of fun j => realCoordinates (V j)) * shear x) i (Fin.last _) =
      (V i).2 - ⟪x, (V i).1⟫ := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [realCoordinates, shear, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  ring

end Stokes

namespace StrictSupport.Frame

open Stokes

variable {u : Space (n+1) → ℝ} {θ : Space (n+1)} (D : Frame u θ)

theorem shear_minor :
    (D.realMatrix * shear (gradient u θ)).submatrix (0 : Fin (n+1)).succ.succAbove
      Fin.castSucc = D.Q := by
  ext i j
  rw [submatrix_apply, shear_spatial]
  cases i using Fin.cases with
  | zero => simp [realMatrix, vectors, realCoordinates, Q]
  | succ i =>
    rw [Fin.succ_succAbove_succ, Fin.zero_succAbove]
    simp [realMatrix, vectors, realCoordinates, Q]

theorem shear_entry (hu : StrictSupport u) (hθ : θ ≠ 0) (i : Fin (n+2)) :
    (D.realMatrix * shear (gradient u θ)) i (Fin.last _) =
      if i = (0 : Fin (n+1)).succ then Real.sqrt (R u θ) else 0 := by
  rw [realMatrix, shear_time]
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero _))]
    simp only [vectors, Fin.cons_zero, D.t_eq hu hθ, sub_self]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simp only [vectors, Fin.cons_succ, Fin.cons_zero, ite_true]
      have he := congrArg (fun x : Space (n+1) => ⟪gradient u θ, x⟫) (hu.N_eq hθ)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at he
      rw [he, hu.κ_N hθ]
      have hp := hu.sqrtR_pos hθ
      field_simp
      rw [Real.sq_sqrt (hu.R_pos hθ).le]
      unfold R
      ring
    | succ i =>
      simp only [vectors, Fin.cons_succ, D.t_eq hu hθ, sub_self, Fin.succ_inj,
        Fin.succ_ne_zero, ite_false]

theorem realMatrix_det (hu : StrictSupport u) (hθ : θ ≠ 0) :
    D.realMatrix.det = (-1 : ℝ) ^ n * Real.sqrt (R u θ) * D.Q.det := by
  have he := det_succ_column (D.realMatrix * shear (gradient u θ)) (Fin.last _)
  rw [det_mul, shear_det, mul_one, Finset.sum_eq_single (0 : Fin (n+1)).succ] at he
  · rw [he, D.shear_entry hu hθ, ite_eq_left rfl, Fin.succAbove_last, D.shear_minor]
    simp only [Fin.val_succ, Fin.val_zero, Fin.val_last,
      show 0 + 1 + (n + 1) = n + 2 by omega, pow_add _ n 2]
    ring
  · intro i _ hi
    rw [D.shear_entry hu hθ, ite_eq_right hi, mul_zero, zero_mul]
  · simp

end StrictSupport.Frame
end KneserPoulsen
