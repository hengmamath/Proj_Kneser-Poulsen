module

public import KneserPoulsen.Lift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.4. Decay in the modified region

All bounds on the moving set Z ≥ L are uniform. On the plateau v = 1
the product r a actually tends to infinity. Away from it the region
eventually misses any fixed point.
-/

public section
open Filter
open scoped Topology

namespace KneserPoulsen.Lift

theorem half_le_u_of_large {k : ℕ} {v : ℝ} (hv : |v| ≤ 1) (h : L k ≤ Z k v) :
    1 / 2 ≤ u k v := by
  have hr := r_pos k hv
  have hru : 2 * r k v ≤ u k v := by
    rw [← r_mul_Z k hv, mul_comm]
    exact mul_le_mul_of_nonneg_left ((two_le_L k).trans h) hr.le
  by_contra! hsmall
  have hu : 0 < u k v := by linarith
  have hr' : r k v < 1 / 2 := by linarith
  nlinarith [r_sq k hv]

theorem half_le_r_mul_a {k : ℕ} {v : ℝ} (hv : |v| ≤ 1) (h : L k ≤ Z k v) :
    1 / 2 ≤ r k v * a k v :=
  (half_le_u_of_large hv h).trans ((r_mul_Z k hv).symm.trans_le
    (mul_le_mul_of_nonneg_left (Z_le_a k v) (r_pos k hv).le))

theorem u_one (k : ℕ) : 1 / 2 ≤ u k 1 := by
  have hL : 2 ≤ L k ^ 4 :=
    (show (2 : ℝ) ≤ 2 ^ 4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (two_le_L k) 4)
  have hε : ε k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL
  rw [u, mul_one]
  linarith

theorem tendsto_r_one : Tendsto (fun k => r k 1) atTop (𝓝 0) := by
  simpa only [r, one_pow, sub_self, Real.sqrt_zero] using
    (((tendsto_u 1).pow 2).const_sub 1).sqrt

theorem plateau_r_bound (k : ℕ) : r k 1 * L k ^ 2 ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  have hp := L_pos k
  have he : ε k * L k ^ 4 = 1 := div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')
  have h : r k 1 ^ 2 ≤ 2 * ε k := by
    rw [r_sq _ (by norm_num : |(1 : ℝ)| ≤ 1), u, mul_one]
    nlinarith [sq_nonneg (ε k)]
  calc
    _ = r k 1 ^ 2 * L k ^ 4 := by ring
    _ ≤ 2 * ε k * L k ^ 4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by linarith

theorem plateau_Z_bound (k : ℕ) : L k ^ 2 / 4 ≤ Z k 1 := by
  rw [Z, le_div_iff₀ (r_pos _ (by norm_num : |(1 : ℝ)| ≤ 1))]
  linarith [plateau_r_bound k, u_one k]

theorem eventually_quadratic : ∀ᶠ k in atTop, 2 * L k ≤ Z k 1 := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 8)] with k hk
  exact le_trans (by nlinarith [L_pos k]) (plateau_Z_bound k)

theorem tendsto_r_mul_a : Tendsto (fun k => r k 1 * a k 1) atTop atTop := by
  have hl : Tendsto (fun k => L k / 8) atTop atTop :=
    tendsto_L.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hl
  filter_upwards [eventually_quadratic] with k hk
  have hp := L_pos k
  have hz : L k / 4 ≤ Z k 1 / L k := by
    rw [le_div_iff₀ hp]
    nlinarith [plateau_Z_bound k]
  rw [a_eq_quadratic hk, show r k 1 * (Z k 1 + Z k 1 ^ 2 / L k) =
    r k 1 * Z k 1 * (1 + Z k 1 / L k) by ring, r_mul_Z _ (by norm_num : |(1 : ℝ)| ≤ 1)]
  nlinarith [u_one k, mul_le_mul (u_one k) hz (by positivity) (by linarith [u_one k])]

theorem tendsto_decay {n : ℕ} (hn : 0 < n) (C : ℝ) :
    Tendsto (fun k => C / (r k 1 * a k 1) ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hn.ne').comp tendsto_r_mul_a)

theorem decay_bound (n : ℕ) {C v : ℝ} (hC : 0 ≤ C) {k : ℕ} (hv : |v| ≤ 1)
    (h : L k ≤ Z k v) :
    C / (r k v * a k v) ^ n ≤ C / (1 / 2) ^ n :=
  div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_left₀ (by norm_num) (half_le_r_mul_a hv h) _)

end KneserPoulsen.Lift
