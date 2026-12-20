module

public import KneserPoulsen.ShrunkDerivatives
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
§10.4. Polar radius and the time component of the light direction
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {p θ y : E}

def polarRadius (u : E → ℝ) (p x : E) := Real.arsinh (sinhρ u p x)

theorem polar_cosh (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p)
    (hθ : ‖θ‖ = 1) :
    Real.cosh (polarRadius u p θ) = L u (timeAxis p) θ := by
  rw [polarRadius, Real.cosh_arsinh, ← hu.polar_sq hp hθ hg,
    Real.sqrt_sq (hu.L_pos _ (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm))).le]

theorem polar_denominator (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p)
    (hθ : ‖θ‖ = 1) :
    sinhρ u p θ * denominator (timeAxis p) 0 (polarDirection u p θ) =
      1 / Real.sqrt (R u θ) - Real.exp (-polarRadius u p θ) / Real.sqrt (1 - ‖p‖ ^ 2) := by
  rw [hu.denominator_mul hp hθ, ← Real.cosh_sub_sinh, hu.polar_cosh hp hg hθ,
    show Real.sinh (polarRadius u p θ) = sinhρ u p θ from Real.sinh_arsinh _,
    κ_timeAxis hp, κ_zero, inner_zero_left, one_mul, sub_zero]
  have he : L u 0 θ = 1 / Real.sqrt (R u θ) := by simp [L, κ_zero]
  rw [he]
  ring

end StrictSupport

open StrictSupport

namespace RegularSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {x p : E} (hu : RegularSupport u)
    (k : ℕ) (hp : ‖p‖ < 1) (hg : Separated (shrunk u k) p) (hx : ‖x‖ = 1) (h : u x = 1)

include hu hp hg hx h in
theorem plateau_polar :
    0 ≤ polarRadius (shrunk u k) p x ∧
    Real.cosh (polarRadius (shrunk u k) p x) =
      (1 - Lift.u k 1 * ⟪p,x⟫) / (Lift.r k 1 * Real.sqrt (1 - ‖p‖ ^ 2)) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  refine ⟨Real.arsinh_nonneg_iff.mpr ((hu.strict_shrunk k).sinhρ_pos hg hn).le, ?_⟩
  rw [(hu.strict_shrunk k).polar_cosh hp hg hx, L, hu.plateau_gradient k hx h,
    hu.plateau_sqrtR k hx h, shrunk_r u k hx, h, real_inner_smul_right, κ_timeAxis hp, timeAxis_eq hp,
    real_inner_smul_left, κ_timeAxis hp]
  ring

omit [FiniteDimensional ℝ E] in
theorem plateau_z (u : E → ℝ) (k : ℕ) {p x : E} (hp : ‖p‖ < 1) (hx : ‖x‖ = 1) (h : u x = 1) :
    z (shrunk u k) (timeAxis p) x =
      (Lift.u k 1 - ⟪p,x⟫) / (Lift.r k 1 * Real.sqrt (1 - ‖p‖ ^ 2)) := by
  rw [z_axis _ hp, κ_timeAxis hp, shrunk_r u k hx, shrunk, h]
  ring

end RegularSupport
end KneserPoulsen
