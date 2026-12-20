module

public import KneserPoulsen.TangentContraction

/-!
§10.3. The first line of (formdiff) for a smooth ambient representative
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace Lift

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

def centerExtension (F : Space (n+1) → Space (n+1)) (a : Space (n+1) → ℝ)
    (x : Space (n+1)) := Real.sqrt (1 + a x ^ 2) • F x

variable {F : Space (n+1) → Space (n+1)} {a : Space (n+1) → ℝ}

theorem center_smooth (hf : ContDiffAt ℝ ∞ F θ) (ha : ContDiffAt ℝ ∞ a θ) :
    ContDiffAt ℝ ∞ (centerExtension F a) θ :=
  ((contDiffAt_const.add (ha.pow 2)).sqrt (by positivity)).smul hf

theorem center_derivative (hf : DifferentiableAt ℝ F θ) (ha : DifferentiableAt ℝ a θ)
    (v : Space (n+1)) :
    fderiv ℝ (centerExtension F a) θ v = Real.sqrt (1 + a θ ^ 2) • fderiv ℝ F θ v +
      (a θ * fderiv ℝ a θ v / Real.sqrt (1 + a θ ^ 2)) • F θ := by
  have h := ((hasFDerivAt_const (1:ℝ) θ).add (ha.hasFDerivAt.pow 2)).sqrt
    (show 1 + a θ ^ 2 ≠ 0 by positivity)
  have he : fderiv ℝ (centerExtension F a) θ = _ := (h.smul hf.hasFDerivAt).fderiv
  rw [he]
  simp only [add_apply, smul_apply, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
    zero_add, nsmul_eq_mul, smul_eq_mul]
  congr 2
  ring

theorem center_form (hf : DifferentiableAt ℝ F θ) (ha : DifferentiableAt ℝ a θ)
    (hn : ‖F θ‖ = 1) {v : Space (n+1)} (ht : ⟪F θ, fderiv ℝ F θ v⟫ = 0) :
    ‖fderiv ℝ (centerExtension F a) θ v‖ ^ 2 - (fderiv ℝ a θ v) ^ 2 =
      (1 + a θ ^ 2) * ‖fderiv ℝ F θ v‖ ^ 2 - (fderiv ℝ a θ v) ^ 2 / (1 + a θ ^ 2) := by
  have hp : 0 < 1 + a θ ^ 2 := by positivity
  rw [center_derivative hf ha, norm_add_sq_real, norm_smul_of_nonneg (Real.sqrt_nonneg _),
    norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs, mul_pow, Real.sq_sqrt hp.le, div_pow,
    Real.sq_sqrt hp.le, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (F θ), ht]
  field_simp
  ring

theorem center_form_le {f : Sphere n → Sphere n}
    (hf : ∀ x : Sphere n, ContDiffAt ℝ ∞ F x.val ∧ F x.val = (f x).val)
    (hl : LipschitzWith 1 f) (x : Sphere n) (ha : DifferentiableAt ℝ a x.val)
    {v : Space (n+1)} (hv : ⟪x.val,v⟫ = 0) :
    ‖fderiv ℝ (centerExtension F a) x.val v‖ ^ 2 - (fderiv ℝ a x.val v) ^ 2 ≤
      (1 + a x.val ^ 2) * ‖v‖ ^ 2 - (fderiv ℝ a x.val v) ^ 2 / (1 + a x.val ^ 2) := by
  obtain ⟨ht,he⟩ := tangent_contraction hf hl x hv
  rw [center_form ((hf x).1.differentiableAt (by simp)) ha
    (by rw [(hf x).2, norm_eq_of_mem_sphere]) ht]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (by positivity)) le_rfl

end Lift
end KneserPoulsen
