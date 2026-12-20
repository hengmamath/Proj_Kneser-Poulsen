module

public import KneserPoulsen.GradientContact

/-!
§5. A pointwise maximum principle for the first derivative of a height

Freezing the lift time at a maximizer turns the Lorentzian energy into
the squared norm of an ordinary homogeneous gradient plus a constant
at the point of equality. The error away from that point has a sign.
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

def energy (u F : E → ℝ) (x : E) : ℝ :=
  ‖gradient F x‖ ^ 2 + ⟪N u x, gradient F x⟫ ^ 2

variable {F : E → ℝ} (hu : StrictSupport u) (hf : SmoothOne F) (hθ : θ ≠ 0)

include hu hf in
theorem energy_zero : DegreeZero (energy u F) := by
  intro t ht x
  rw [energy, N, hu.gradient_zero _ ht, hf.gradient_zero _ ht]
  rfl

include hu hf hθ in
theorem energy_continuous : ContinuousAt (energy u F) θ :=
  ((hf.diff_gradient hθ).continuousAt.norm.pow _).add
    (((hu.N_smooth hθ).continuousAt.inner (hf.diff_gradient hθ).continuousAt).pow _)

include hu hθ in
theorem liftTime_inner (F : E → ℝ) : ⟪gradient u θ, liftSpace u F θ⟫ = liftTime u F θ := by
  rw [liftSpace, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := div_mul_cancel₀ ⟪gradient u θ,gradient F θ⟫ (hu.R_pos hθ).ne'
  change liftTime u F θ * (1 - ‖gradient u θ‖ ^ 2) = _ at h
  linarith

include hu hf hθ in
theorem energy_freeze (t : ℝ) :
    energy u F θ = ‖gradient (F + t • u) θ‖ ^ 2 - t ^ 2 +
      R u θ * (t - liftTime u F θ) ^ 2 := by
  have he : gradient (F + t • u) θ = liftSpace u F θ + (t - liftTime u F θ) • gradient u θ := by
    rw [gradient_line hf hu.smoothOne hθ, liftSpace, sub_smul]
    abel
  unfold energy
  rw [← hu.height_length_sq hθ, he, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_add_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (gradient u θ) (liftSpace u F θ),
    hu.liftTime_inner hθ, real_inner_self_eq_norm_sq (x := gradient u θ), R]
  ring

include hu hf hθ in
theorem freeze_maximum (hm : IsLocalMax (energy u F) θ) :
    IsLocalMax (fun y => ‖gradient (F + liftTime u F θ • u) y‖) θ := by
  filter_upwards [hm, eventually_ne_nhds hθ] with y hy hn
  change energy u F y ≤ energy u F θ at hy
  rw [hu.energy_freeze hf hn (liftTime u F θ), hu.energy_freeze hf hθ (liftTime u F θ),
    sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hy
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [mul_nonneg (hu.R_pos hn).le (sq_nonneg (liftTime u F θ - liftTime u F y))]

include hu hf hθ in
theorem freeze_hessian (v : E) :
    ⟪fderiv ℝ (gradient (F + liftTime u F θ • u)) θ v, v⟫ =
      r u θ * W u F θ v v := by
  rw [hu.W_formula hθ hf, mul_div_cancel₀ _ (hu.r_pos hθ).ne',
    hessian_line hf hu.smoothOne hθ, add_apply, smul_apply, inner_add_left, real_inner_smul_left]

include hu hf hθ in
theorem energy_maximum (hh : ‖θ‖ = 1) (hm : IsLocalMax (energy u F) θ)
    (hp : ∀ v : E, ⟪θ,v⟫ = 0 → v ≠ 0 → 0 < W u F θ v v)
    (hne : ∃ v : E, ⟪θ,v⟫ = 0 ∧ v ≠ 0) :
    0 ≤ F θ / r u θ ∧ energy u F θ = (F θ / r u θ) ^ 2 := by
  have hd (v : E) (hv : ⟪θ,v⟫ = 0) (hn : v ≠ 0) :=
    (hu.freeze_hessian hf hθ v).symm ▸ mul_pos (hu.r_pos hθ) (hp v hv hn)
  obtain ⟨c,hc,he⟩ := gradient_maximum (hf.add (hu.smoothOne.smul (liftTime u F θ))) hθ hh
    (hu.freeze_maximum hf hθ hm) hd hne
  rw [gradient_line hf hu.smoothOne hθ] at he
  change liftSpace u F θ = c • θ at he
  have ht : liftTime u F θ = c * u θ := by
    rw [← hu.liftTime_inner hθ, he, real_inner_smul_right, hu.contact hθ]
  have ha : F θ / r u θ = c * r u θ := by
    rw [← hu.lift_height hθ hf, he, ht, b, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hr := hu.r_pos hθ
    field_simp
    rw [hu.r_sq hθ]
    ring
  refine ⟨ha.trans_ge (mul_nonneg hc (hu.r_pos hθ).le), ?_⟩
  unfold energy
  rw [ha, ← hu.height_length_sq hθ, he, ht, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow, mul_pow, hu.r_sq hθ]
  ring

end StrictSupport
end KneserPoulsen
