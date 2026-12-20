module

public import KneserPoulsen.ConeDifference

/-!
§5. Differences of normalized densities

A lower bound of one on both lengths turns absolute errors in the
length into relative errors, with the same denominator as the value.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {x y z a b A L M T : ℝ}

theorem ratio_difference_aux (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 0 < z)
    (hL : 0 ≤ L) (hxz : z ≤ L * x) (hyz : z ≤ L * y) (k : ℕ) :
    |(z/x)^k - (z/y)^k| ≤ (k:ℝ) * |x-y| * L^k := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  have ha := (div_le_iff₀ hx').mpr hxz
  have hb := (div_le_iff₀ hy').mpr hyz
  have hd : |z/x - z/y| ≤ |x-y| * L := by
    rw [show z/x - z/y = (y-x)*(z/x)/y by field_simp,
      abs_div, abs_mul, abs_sub_comm y x, abs_of_pos hy', abs_of_pos (div_pos hz hx')]
    exact (div_le_self (by positivity) hy).trans (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (z/x)^(k+1) - (z/y)^(k+1) =
      ((z/x)^k - (z/y)^k)*(z/x) + (z/y)^k*(z/x-z/y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hz hx'), abs_of_pos (pow_pos (div_pos hz hy') _)]
    refine (add_le_add (mul_le_mul ih ha (by positivity) (by positivity))
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hb k) hd (abs_nonneg _) (by positivity))).trans_eq ?_
    push_cast
    ring

theorem ratio_difference (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 0 < z)
    (hL : 0 ≤ L) (hxz : z ≤ L * x) (hyz : z ≤ L * y) (k : ℕ) :
    |a / x^k - b / y^k| * z^k ≤ (|a-b| + |b| * k * |x-y|) * L^k := by
  rw [← abs_of_pos (pow_pos hz k), ← abs_mul,
    show (a/x^k - b/y^k)*z^k = (a-b)*(z/x)^k + b*((z/x)^k - (z/y)^k) by
      rw [div_pow, div_pow]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos (div_pos hz (zero_lt_one.trans_le hx)) _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_pos hz (zero_lt_one.trans_le hx)).le
      ((div_le_iff₀ (zero_lt_one.trans_le hx)).mpr hxz) k) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (ratio_difference_aux hx hy hz hL hxz hyz k)
      (abs_nonneg _))).trans_eq ?_
  ring

theorem ratio_difference_bound {U : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 0 < z)
    (hL : 0 ≤ L) (hxz : z ≤ L * x) (hyz : z ≤ L * y) (k : ℕ)
    (hM : 0 ≤ M) (hb : |b| ≤ M) (hd : |a-b| ≤ A * T * M)
    (hxy : |x-y| ≤ T * U) :
    |a/x^k - b/y^k| ≤ (A + k * U) * L^k * T * (M / z^k) := by
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hz _)]
  refine (ratio_difference hx hy hz hL hxz hyz k).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (add_le_add hd (mul_le_mul (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
      hxy (abs_nonneg _) (by positivity))) (pow_nonneg hL k)).trans_eq ?_
  ring

end KneserPoulsen
