module

public import KneserPoulsen.PlateauPolar

/-!
§10.4. Pointwise calculation of the old density at level one
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : RegularSupport u) (p : Space (n+1))

def oldDensity (hu : RegularSupport u) (p : Space (n+1)) (k : ℕ) :=
  (hu.strict_shrunk k).roundCost p ((hu.strict_shrunk k).ambientHeight 0)

def raisedDensity (hu : RegularSupport u) (p : Space (n+1)) (k : ℕ) :=
  (hu.strict_shrunk k).roundCost p ((hu.strict_shrunk k).raised k)

include hu in
theorem plateau_second (k : ℕ) (x : Sphere n) (h : u x.val = 1)
    (D : Frame (shrunk u k) x.val) :
    D.second = Lift.u k 1 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hx := norm_eq_of_mem_sphere x
  ext i j
  rw [Frame.second, Matrix.of_apply, hu.plateau_II k hx h (D.tangent hx i) (D.tangent hx j),
    D.orthonormal (hu.strict_shrunk k) (ne_zero_of_mem_unit_sphere x), Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]

include hu in
theorem plateau_curvature (k : ℕ) (x : Sphere n) (h : u x.val = 1) :
    curvature (shrunk u k) x.val n = Lift.u k 1 ^ n := by
  let D := (hu.strict_shrunk k).basisAt x
  rw [← D.second_det (hu.strict_shrunk k) (norm_eq_of_mem_sphere x),
    hu.plateau_second k x h, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

private theorem combine_polar (n : ℕ) {r s z d e c a : ℝ} (hr : 0 < r)
    (he : s*d = 1/r - e/c) :
    r / r^(n+1) * (z * a^n / (s^(n+1) * d^n)) =
      z / s * (a^n / (1 - r*e/c)^n) := by
  have hd : 1 - r*e/c = r*(s*d) := by
    rw [he, mul_sub, mul_div_cancel₀ _ hr.ne', mul_div_assoc]
  have h : r / r ^ (n+1) = 1 / r^n := by rw [pow_succ]; field_simp
  rw [hd, mul_pow, mul_pow s, h, pow_succ]
  ring

variable {p : Space (n+1)}

theorem plateau_cost (hn : 2 ≤ n) (k : ℕ) (hp : ‖p‖ < 1) (hg : Separated (shrunk u k) p)
    (x : Sphere n) (h : u x.val = 1) :
    hu.oldDensity p k x = Lift.plateauJacobian n k ⟪p,x.val⟫ (Real.sqrt (1 - ‖p‖ ^ 2))
      (polarRadius (shrunk u k) p x.val) := by
  have hx := norm_eq_of_mem_sphere x
  have he := (hu.strict_shrunk k).polar_denominator hp hg hx
  rw [hu.plateau_sqrtR k hx h] at he
  rw [oldDensity, (hu.strict_shrunk k).roundCost_origin hp hg hn, areaDensity,
    volumeFactor, hu.plateau_sqrtR k hx h, hu.plateau_curvature k x h,
    combine_polar _ ((hu.strict_shrunk k).r_pos (ne_zero_of_mem_unit_sphere x)) he,
    plateau_z _ k hp hx h, shrunk_r u k hx, h, Lift.plateauJacobian,
    show Real.sinh (polarRadius (shrunk u k) p x.val) = sinhρ (shrunk u k) p x.val from
      Real.sinh_arsinh _]

end RegularSupport
end KneserPoulsen
