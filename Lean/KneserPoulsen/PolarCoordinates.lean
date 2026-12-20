module

public import KneserPoulsen.SupportGeometry

/-!
§3.4. Polar decomposition of the unit normal

We work with sinh ρ and cosh ρ directly. The two components are
recovered by the spatial block of the boost from the time axis.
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

variable (hu : StrictSupport u)
include hu

theorem L_eq (w : E) (hθ : θ ≠ 0) :
    L u w θ = κ w * κ (N u θ) - ⟪w, N u θ⟫ := by
  rw [hu.κ_N hθ, L, N, timeAxis, real_inner_smul_right, R, div_eq_mul_inv, sub_mul,
    mul_comm ⟪w, gradient u θ⟫]

theorem polar_spatial (hp : ‖p‖ < 1) (hθ : ‖θ‖ = 1) :
    sinhρ u p θ • polarDirection u p θ =
      boostLinear (timeAxis p) (N u θ) - κ (N u θ) • timeAxis p := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  rw [polarDirection_unit _ _ hθ, sinhρ, div_eq_inv_mul, mul_smul, norm_smul_normalize,
    normalRay_unit _ _ hθ, map_sub, boostLinear_point (timeAxis_eq hp), hu.κ_N hn,
    smul_sub, ← map_smul]
  rfl

theorem polar_space (hp : ‖p‖ < 1) (hθ : ‖θ‖ = 1) :
    sinhρ u p θ • boostLinear (timeAxis p) (polarDirection u p θ) =
      N u θ - L u (timeAxis p) θ • timeAxis p := by
  rw [← map_smul, hu.polar_spatial hp hθ, map_sub, boostLinear_twice, map_smul, boostLinear_self,
    smul_smul, hu.L_eq _ (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)), sub_smul,
    mul_comm (κ (timeAxis p))]
  abel

theorem polar_time (hp : ‖p‖ < 1) (hθ : ‖θ‖ = 1) :
    sinhρ u p θ * ⟪timeAxis p, polarDirection u p θ⟫ =
      κ (N u θ) - L u (timeAxis p) θ * κ (timeAxis p) := by
  rw [← real_inner_smul_right, hu.polar_spatial hp hθ, inner_sub_right,
    boostLinear_tangent, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu.L_eq _ (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)),
    show ‖timeAxis p‖ ^ 2 = κ (timeAxis p) ^ 2 - 1 by linarith [κ_sq (timeAxis p)]]
  ring

theorem polar_sq (hp : ‖p‖ < 1) (hθ : ‖θ‖ = 1) (hg : Separated u p) :
    L u (timeAxis p) θ ^ 2 = 1 + sinhρ u p θ ^ 2 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have hi := boostLinear_inner (timeAxis p) (N u θ) (N u θ)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hi
  have he := congrArg (fun v => ‖v‖ ^ 2) (hu.polar_spatial hp hθ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hu.sinhρ_pos hg hn),
    (hu.polarDirection_extension hg).norm, hθ, mul_one, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm, boostLinear_tangent, norm_smul, Real.norm_eq_abs,
    abs_of_pos (κ_pos _)] at he
  rw [hu.L_eq _ hn, he, sub_sq, mul_pow, κ_sq, κ_sq,
    show ‖boostLinear (timeAxis p) (N u θ)‖ ^ 2 =
      ‖N u θ‖ ^ 2 + ⟪timeAxis p, N u θ⟫ ^ 2 by nlinarith,
    mul_pow, κ_sq]
  ring

theorem denominator_mul (hp : ‖p‖ < 1) (hθ : ‖θ‖ = 1) (w : E) :
    sinhρ u p θ * denominator (timeAxis p) w (polarDirection u p θ) =
      L u w θ + (sinhρ u p θ - L u (timeAxis p) θ) *
        (κ w * κ (timeAxis p) - ⟪w, timeAxis p⟫) := by
  rw [denominator, mul_sub, mul_left_comm, mul_add, hu.polar_time hp hθ,
    inner_add_right, mul_add _ ⟪w, timeAxis p⟫, ← real_inner_smul_right _ _ _,
    ← real_inner_smul_right _ _ _, hu.polar_space hp hθ, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right,
    hu.L_eq w (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm))]
  ring

end StrictSupport
end KneserPoulsen
