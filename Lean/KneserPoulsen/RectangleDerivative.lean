module

public import KneserPoulsen.RectangleMap

/-!
# Derivatives of the explicit complex map

The two height derivatives are the initial lifts of the directions.
The angular derivative splits into a varying real lift and a multiple
of the derivative of the normal.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {S K W N : (Fin n → ℝ) → Fin (n+2) → ℂ}

theorem direction_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} {w : F}
    (hf : DifferentiableAt ℝ f x) (h : ∀ l : ℝ, f (x + l • v) = f x + l • w) :
    fderiv ℝ f x v = w := by
  have h₁ := directional hf v
  simp_rw [h] at h₁
  have h₂ : HasDerivAt (fun l : ℝ => f x + l • w) w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (f x))
  exact h₁.unique h₂

variable (h : NormalLine (rectangle S K W N)) (r u t : ℝ) (y : Fin n → ℝ)

include h

theorem first_deriv :
    fderiv ℝ (rectangle S K W N) (corner r u t y) (basisVector 0) = K y := by
  apply direction_affine (h.smooth.differentiable (by simp) _)
  intro l
  rw [shift_first, rectangle_apply, rectangle_apply, add_smul]
  abel

theorem second_deriv :
    fderiv ℝ (rectangle S K W N) (corner r u t y) (basisVector (0 : Fin (n+2)).succ) = W y := by
  apply direction_affine (h.smooth.differentiable (by simp) _)
  intro l
  rw [shift_second, rectangle_apply, rectangle_apply, add_smul]
  abel

theorem third_deriv :
    fderiv ℝ (rectangle S K W N) (corner r u t y) (basisVector (axis n)) = Complex.I • N y := by
  apply direction_affine (h.smooth.differentiable (by simp) _)
  intro l
  rw [shift_third, rectangle_apply, rectangle_apply, add_smul, ← add_assoc]

theorem angular_deriv {U : (Fin n → ℝ) → Fin (n+2) → ℂ}
    (hu : DifferentiableAt ℝ U y) (hn : DifferentiableAt ℝ N y)
    (he : ∀ z, S z + r • K z + u • W z = U z) (j : Fin n) :
    fderiv ℝ (rectangle S K W N) (corner r u t y) (basisVector j.succ.succ.succ) =
      fderiv ℝ U y (basisVector j) + t • (Complex.I • fderiv ℝ N y (basisVector j)) := by
  have hd := directional (h.smooth.differentiable (by simp) (corner r u t y))
    (basisVector j.succ.succ.succ)
  simp_rw [corner_shift, rectangle_apply, he] at hd
  exact hd.unique ((directional hu (basisVector j)).add
    (((directional hn (basisVector j)).const_smul Complex.I).const_smul t))

theorem rows_zero :
    rows (rectangle S K W N) 0 (corner r u t y) 0 = W y ∧
      rows (rectangle S K W N) 0 (corner r u t y) (0 : Fin (n+1)).succ = Complex.I • N y ∧
      ∀ j : Fin n, rows (rectangle S K W N) 0 (corner r u t y) j.succ.succ =
        fderiv ℝ (rectangle S K W N) (corner r u t y) (basisVector j.succ.succ.succ) := by
  simp only [rows, Fin.removeNth_apply, Fin.zero_succAbove]
  exact ⟨second_deriv h r u t y, third_deriv h r u t y, fun _ => rfl⟩

theorem rows_one :
    rows (rectangle S K W N) (0 : Fin (n+2)).succ (corner r u t y) 0 = K y ∧
      rows (rectangle S K W N) (0 : Fin (n+2)).succ (corner r u t y) (0 : Fin (n+1)).succ =
        Complex.I • N y ∧
      ∀ j : Fin n, rows (rectangle S K W N) (0 : Fin (n+2)).succ (corner r u t y) j.succ.succ =
        fderiv ℝ (rectangle S K W N) (corner r u t y) (basisVector j.succ.succ.succ) := by
  simp only [rows, Fin.removeNth_apply]
  exact ⟨first_deriv h r u t y, third_deriv h r u t y, fun _ => rfl⟩

end Stokes
end KneserPoulsen
