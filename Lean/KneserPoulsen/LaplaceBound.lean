module

public import KneserPoulsen.Weights
public import KneserPoulsen.HyperbolicMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# §9.3. From the variational identities to the trace bound

The two measures below represent (A : II) dV_g and M[s] dV_g.
No absolute continuity with respect to round measure is assumed. The first
derivative at the local minimum gives contact for the second measure.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen.Hyperbolic

def weightConstant (n : ℕ) (α : ℝ) : ℝ := 2 ^ (2 * n + 2) / (1 - α)

def laplaceConstant (n : ℕ) (α ρ : ℝ) : ℝ :=
  weightConstant n α * (1 + Real.exp (2 * ρ) * Real.cosh ρ ^ 2)

theorem weightConstant_pos (n : ℕ) {α : ℝ} (hα : α < 1) : 0 < weightConstant n α :=
  div_pos (by positivity) (sub_pos.mpr hα)

theorem laplaceConstant_pos (n : ℕ) {α : ℝ} (hα : α < 1) (ρ : ℝ) :
    0 < laplaceConstant n α ρ :=
  mul_pos (weightConstant_pos n hα) (by positivity)

variable {n : ℕ} {ρ α β δ value trace : ℝ}
  {v : EuclideanSpace ℝ (Fin (n + 1))}
  {a : Sphere n → ℝ} {Q : Sphere n → EuclideanSpace ℝ (Fin (n + 1))}

/-- Data from Lemma 9.2, Lemma 6.4 and the obstacle comparison. The metric
estimate and mixed estimate here have already been tested against their
respective nonnegative weights. The local minimum is proved separately. -/
structure Trial (v : EuclideanSpace ℝ (Fin (n + 1)))
    (a : Sphere n → ℝ) (Q : Sphere n → EuclideanSpace ℝ (Fin (n + 1)))
    (α β δ value trace : ℝ) where
  μ : Measure (Sphere n)
  ν : Measure (Sphere n)
  s : Sphere n → ℝ
  Y : Sphere n → ℝ
  d : Sphere n → ℝ
  w : Sphere n → ℝ
  gap : ∀ θ, κ v * a θ - ⟪v, Q θ⟫ = s θ + Y θ
  nonneg : ∀ θ, 0 ≤ Y θ
  integrable_gap : Integrable Y ν
  height : ∀ θ, |a θ| ≤ d θ
  ratio : ∀ θ, w θ ∈ Icc (0 : ℝ) 1
  int_old : Integrable (fun θ => w θ * (1 + s θ ^ 2)) μ
  int_new : Integrable (fun θ => w θ * (1 + a θ ^ 2)) μ
  int_gap : Integrable (fun θ => Y θ * d θ) μ
  weight : (∫ θ, w θ * (1 + s θ ^ 2) ∂μ) ≤ weightConstant n α * value
  metric : ℝ
  mixed : ℝ
  metric_bound : -δ * (∫ θ, w θ * (1 + a θ ^ 2) ∂μ) ≤ metric
  mixed_bound : (β - α) * (∫ θ, Y θ * d θ ∂μ) -
    (2 * (n : ℝ) + 1) * (∫ θ, Y θ * d θ ∂ν) ≤ mixed
  trial : ℝ → ℝ
  first : HasDerivAt trial (∫ θ, Y θ ∂ν) 0
  second : ℝ
  derivative : SecondAtZero trial second
  laplace : -trace = metric + 2 / κ v * mixed + (1 / κ v ^ 2) * second

namespace Trial

theorem second_nonneg (T : Trial v a Q α β δ value trace)
    (hm : IsLocalMin T.trial 0) : 0 ≤ T.second := T.derivative.nonneg hm

theorem contact (T : Trial v a Q α β δ value trace) (hm : IsLocalMin T.trial 0) :
    ∀ᵐ θ ∂T.ν, T.Y θ = 0 :=
  (integral_eq_zero_iff_of_nonneg T.nonneg T.integrable_gap).mp (hm.hasDerivAt_eq_zero T.first)

theorem mixed_lower (T : Trial v a Q α β δ value trace) (hmin : IsLocalMin T.trial 0) :
    (β - α) * (∫ θ, T.Y θ * T.d θ ∂T.μ) ≤ T.mixed := by
  have h : (∫ θ, T.Y θ * T.d θ ∂T.ν) = 0 := by
    have he : (fun θ => T.Y θ * T.d θ) =ᵐ[T.ν] (fun _ => (0 : ℝ)) :=
      (T.contact hmin).mono fun θ hθ => by simp only [hθ, zero_mul]
    rw [integral_congr_ae he, integral_zero]
  have hm := T.mixed_bound
  rwa [h, mul_zero, sub_zero] at hm

theorem joint (T : Trial v a Q α β δ value trace) (hm : IsLocalMin T.trial 0) :
    (∫ θ, 2 * (β - α) / κ v * (T.Y θ * T.d θ) -
      δ * (T.w θ * (1 + a θ ^ 2)) ∂T.μ) ≤ -trace := by
  have hp := κ_pos v
  rw [integral_sub (T.int_gap.const_mul _) (T.int_new.const_mul _),
    integral_const_mul, integral_const_mul, T.laplace]
  have h := mul_le_mul_of_nonneg_left (T.mixed_lower hm) (show 0 ≤ 2 / κ v by positivity)
  have hd := mul_nonneg (show 0 ≤ 1 / κ v ^ 2 by positivity) (T.second_nonneg hm)
  rw [show 2 * (β - α) / κ v = 2 / κ v * (β - α) by ring, mul_assoc (2 / κ v)]
  linarith [T.metric_bound]

theorem trace_le (T : Trial v a Q α β δ value trace) (hm : IsLocalMin T.trial 0)
    (hv : ‖v‖ ≤ Real.sinh ρ) (hq : ∀ θ, ‖Q θ‖ ^ 2 = 1 + a θ ^ 2) (hval : value ≤ 1)
    (hα : α < 1) (hδ : 0 ≤ δ)
    (hallow : δ ≤ (β - α) / (Real.exp ρ * Real.cosh ρ)) :
    trace ≤ laplaceConstant n α ρ * δ := by
  let D := δ * (1 + Real.exp (2 * ρ) * Real.cosh ρ ^ 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have h : (∫ θ, -D * (T.w θ * (1 + T.s θ ^ 2)) ∂T.μ) ≤ -trace := by
    refine le_trans ?_ (T.joint hm)
    apply integral_mono (T.int_old.const_mul _) ((T.int_gap.const_mul _).sub (T.int_new.const_mul _))
    intro θ
    dsimp only [Pi.sub_apply]
    rw [show δ * (T.w θ * (1 + a θ ^ 2)) = δ * T.w θ * (1 + a θ ^ 2) by ring]
    exact joint_absorption hv (hq θ) (T.nonneg θ) (T.gap θ) (T.height θ)
      (T.ratio θ).1 (T.ratio θ).2 hδ hallow
  rw [integral_const_mul] at h
  have hw := T.weight.trans (mul_le_of_le_one_right (weightConstant_pos n hα).le hval)
  have hw' := mul_le_mul_of_nonneg_left hw hD
  unfold D at h hw'
  unfold laplaceConstant
  linarith

end Trial
end KneserPoulsen.Hyperbolic
