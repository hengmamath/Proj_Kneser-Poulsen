module

public import KneserPoulsen.LiftDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.4. The old density on the plateau

Here b is the inner product of the chosen interior point with the direction
and c is the positive square root of one minus the squared norm of that point.
Only the displayed Jacobian formula and the expression for cosh ρ are used.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace KneserPoulsen.Lift

def plateauJacobian (n k : ℕ) (b c ρ : ℝ) : ℝ :=
  ((u k 1 - b) / (r k 1 * c)) / Real.sinh ρ *
    (u k 1 ^ n / (1 - r k 1 * Real.exp (-ρ) / c) ^ n)

theorem plateauJacobian_tendsto (n : ℕ) {b c : ℝ} (hb : b < 1) (hc : 0 < c)
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ k in atTop, 0 ≤ ρ k)
    (he : ∀ᶠ k in atTop, Real.cosh (ρ k) = (1 - u k 1 * b) / (r k 1 * c)) :
    Tendsto (fun k => plateauJacobian n k b c (ρ k)) atTop (𝓝 1) := by
  have hsmall : Tendsto (fun k => r k 1 * Real.exp (-ρ k)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => mul_nonneg
      (r_pos _ (by norm_num : |(1 : ℝ)| ≤ 1)).le (Real.exp_pos _).le) ?_ tendsto_r_one
    filter_upwards [hρ] with k hk
    exact mul_le_of_le_one_right (r_pos _ (by norm_num : |(1 : ℝ)| ≤ 1)).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk))
  have hsinh : Tendsto (fun k => r k 1 * c * Real.sinh (ρ k)) atTop (𝓝 (1 - b)) := by
    have h := (((tendsto_u 1).mul_const b).const_sub 1).sub (hsmall.mul_const c)
    rw [one_mul, zero_mul, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [he] with k hk
    have hmul : r k 1 * c * Real.cosh (ρ k) = 1 - u k 1 * b := by
      rw [hk, mul_div_cancel₀ _ (mul_pos (r_pos _ (by norm_num : |(1 : ℝ)| ≤ 1)) hc).ne']
    rw [← Real.cosh_sub_sinh]
    linarith
  have hr := ((tendsto_u 1).sub_const b).div hsinh (sub_pos.mpr hb).ne'
  rw [div_self (sub_pos.mpr hb).ne'] at hr
  have hd := (((hsmall.div_const c).const_sub 1).pow n)
  rw [zero_div, sub_zero, one_pow] at hd
  have hresult := hr.mul (((tendsto_u 1).pow n).div hd one_ne_zero)
  rw [one_pow, div_one, mul_one] at hresult
  simpa only [plateauJacobian, Pi.div_apply, div_div] using hresult

end KneserPoulsen.Lift
