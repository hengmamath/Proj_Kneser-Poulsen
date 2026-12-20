module

public import KneserPoulsen.CapFraction
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §10.3. The lift and the two asymptotic regimes

We restrict shrinkage to the sequence ε = 1/(k+2)^4. Thus L = k+2.
This suffices for the comparison. The variables v and y stand for the
fixed value of the smoothed support and an inner product with a center.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace KneserPoulsen.Lift

def L (k : ℕ) : ℝ := (k : ℝ) + 2

def ε (k : ℕ) : ℝ := 1 / L k ^ 4

def δ (k : ℕ) : ℝ := 4 / L k ^ 2

def u (k : ℕ) (v : ℝ) : ℝ := (1 - ε k) * v

def r (k : ℕ) (v : ℝ) : ℝ := Real.sqrt (1 - u k v ^ 2)

def Z (k : ℕ) (v : ℝ) : ℝ := u k v / r k v

def φ (k : ℕ) (t : ℝ) : ℝ :=
  t + t ^ 2 / L k * Real.smoothTransition (t / L k - 1)

def a (k : ℕ) (v : ℝ) : ℝ := φ k (Z k v)

def X (k : ℕ) (ρ v y : ℝ) : ℝ :=
  Real.cosh ρ * a k v - Real.sinh ρ * Real.sqrt (1 + a k v ^ 2) * y

theorem two_le_L (k : ℕ) : 2 ≤ L k := le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem L_pos (k : ℕ) : 0 < L k := by unfold L; positivity

theorem ε_pos (k : ℕ) : 0 < ε k := one_div_pos.mpr (pow_pos (L_pos k) _)

theorem ε_lt_one (k : ℕ) : ε k < 1 :=
  (div_lt_one (pow_pos (L_pos k) 4)).mpr
    (one_lt_pow₀ (by linarith [two_le_L k]) (by decide))

theorem δ_pos (k : ℕ) : 0 < δ k := div_pos (by norm_num) (pow_pos (L_pos k) _)

theorem tendsto_L : Tendsto L atTop atTop :=
  tendsto_atTop_mono (fun k => show (k : ℝ) ≤ L k from le_add_of_nonneg_right (by norm_num))
    tendsto_natCast_atTop_atTop

theorem tendsto_ε : Tendsto ε atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_L)

theorem tendsto_δ : Tendsto δ atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_L)

theorem tendsto_u (v : ℝ) : Tendsto (fun k => u k v) atTop (𝓝 v) := by
  simpa only [u, sub_zero, one_mul] using (tendsto_ε.const_sub 1).mul_const v

theorem abs_u_lt (k : ℕ) {v : ℝ} (hv : |v| ≤ 1) : |u k v| < 1 := by
  rw [u, abs_mul, abs_of_pos (sub_pos.mpr (ε_lt_one k))]
  exact (mul_le_of_le_one_right (sub_pos.mpr (ε_lt_one k)).le hv).trans_lt
    (sub_lt_self _ (ε_pos k))

theorem r_sq_pos (k : ℕ) {v : ℝ} (hv : |v| ≤ 1) : 0 < 1 - u k v ^ 2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (abs_u_lt k hv)
  nlinarith

theorem r_pos (k : ℕ) {v : ℝ} (hv : |v| ≤ 1) : 0 < r k v :=
  Real.sqrt_pos.mpr (r_sq_pos k hv)

theorem r_le (k : ℕ) (v : ℝ) : r k v ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨zero_le_one, by nlinarith [sq_nonneg (u k v)]⟩

theorem r_sq (k : ℕ) {v : ℝ} (hv : |v| ≤ 1) : r k v ^ 2 = 1 - u k v ^ 2 :=
  Real.sq_sqrt (r_sq_pos k hv).le

theorem r_mul_Z (k : ℕ) {v : ℝ} (hv : |v| ≤ 1) : r k v * Z k v = u k v :=
  mul_div_cancel₀ _ (r_pos k hv).ne'

theorem sqrt_one_add_Z_sq (k : ℕ) {v : ℝ} (hv : |v| ≤ 1) :
    Real.sqrt (1 + Z k v ^ 2) = 1 / r k v := by
  have hp := r_pos k hv
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  unfold Z
  field_simp
  linarith [r_sq k hv]

theorem tendsto_Z {v : ℝ} (hv : |v| < 1) :
    Tendsto (fun k => Z k v) atTop (𝓝 (v / Real.sqrt (1 - v ^ 2))) := by
  have hp : 0 < 1 - v ^ 2 := by obtain ⟨_, _⟩ := abs_lt.mp hv; nlinarith
  exact (tendsto_u v).div ((((tendsto_u v).pow 2).const_sub 1).sqrt)
    (Real.sqrt_pos.mpr hp).ne'

theorem eventually_Z_lt {v : ℝ} (hv : |v| < 1) : ∀ᶠ k in atTop, Z k v < L k := by
  let M := v / Real.sqrt (1 - v ^ 2) + 1
  filter_upwards [(tendsto_Z hv).eventually (gt_mem_nhds
    (show v / Real.sqrt (1 - v ^ 2) < M from lt_add_one _)),
    tendsto_L.eventually (eventually_ge_atTop M)] with k hk hk'
  exact lt_of_lt_of_le hk hk'

theorem Z_le_a (k : ℕ) (v : ℝ) : Z k v ≤ a k v :=
  le_add_of_nonneg_right (mul_nonneg (div_nonneg (sq_nonneg _) (L_pos k).le)
    (Real.smoothTransition.nonneg _))

theorem a_eq_Z {k : ℕ} {v : ℝ} (h : Z k v ≤ L k) : a k v = Z k v := by
  rw [a, φ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one (L_pos k)).mpr h)),
    mul_zero, add_zero]

theorem a_eq_quadratic {k : ℕ} {v : ℝ} (h : 2 * L k ≤ Z k v) :
    a k v = Z k v + Z k v ^ 2 / L k := by
  have h' : 2 ≤ Z k v / L k := (le_div_iff₀ (L_pos k)).mpr h
  rw [a, φ, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem X_eq {k : ℕ} {v : ℝ} (hv : |v| ≤ 1) (h : Z k v ≤ L k) (ρ y : ℝ) :
    X k ρ v y = (Real.cosh ρ * u k v - Real.sinh ρ * y) / r k v := by
  rw [X, a_eq_Z h, sqrt_one_add_Z_sq k hv, Z]
  ring

end KneserPoulsen.Lift
