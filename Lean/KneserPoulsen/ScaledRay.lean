module

public import KneserPoulsen.LiftAdmissible

/-!
§10.4. Homogeneous scaling on a positive-height ray

The two rescaled endpoints have the same matrix and density factors.
Every intermediate point is a convex combination in the product space.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

open MeasureTheory Metric

abbrev ScaledData (n : ℕ) := Matrix (Fin n) (Fin n) ℝ × ℝ × ℝ × HeightJet n

def scaleValue (q : ScaledData n) := scaledDensity q.1 q.2.1 q.2.2.1 q.2.2.2

theorem scaleValue_continuous {q : ScaledData n} (h : q.2.2.2.1 ≠ 0) :
    ContinuousAt scaleValue q := by
  have hp : 0 < q.2.2.1 ^ 2 + ‖q.2.2.2.1‖ ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr h) _)
  exact (smooth_scaledDensity contDiffAt_fst contDiffAt_snd.fst
    contDiffAt_snd.snd.fst contDiffAt_snd.snd.snd hp).continuousAt

variable {a z : ℝ} (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (U V : HeightJet n)

theorem mix_data (ha : 0 < a) (hz : 0 < z) (ht : 0 < t) :
    ((1+t)⁻¹ • ((B,γ,a⁻¹,a⁻¹ • U) : ScaledData n) +
      (t / (1+t)) • ((B,γ,0,z⁻¹ • V) : ScaledData n)) =
        (B,γ,(a*(1+t))⁻¹,(a*(1+t))⁻¹ • (U + (t * (a/z)) • V)) := by
  have h : (1+t)⁻¹ + t/(1+t) = 1 := by field_simp
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (1+t)⁻¹ • B + (t/(1+t)) • B = B
    rw [← add_smul, h, one_smul]
  · change (1+t)⁻¹ • γ + (t/(1+t)) • γ = γ
    rw [← add_smul, h, one_smul]
  · change (1+t)⁻¹ * a⁻¹ + (t/(1+t)) * (0:ℝ) = _
    dsimp only
    rw [mul_zero, add_zero, mul_inv, mul_comm]
  · change (1+t)⁻¹ • (a⁻¹ • U) + (t/(1+t)) • (z⁻¹ • V) =
      (a*(1+t))⁻¹ • (U + (t * (a/z)) • V)
    rw [smul_smul, smul_smul, smul_add, smul_smul]
    congr 2 <;> field_simp

theorem mix_value (ha : 0 < a) (hz : 0 < z) (ht : 0 < t) :
    scaleValue ((1+t)⁻¹ • ((B,γ,a⁻¹,a⁻¹ • U) : ScaledData n) +
      (t / (1+t)) • ((B,γ,0,z⁻¹ • V) : ScaledData n)) =
        (1+t)^(n+1) * (a^(n+1) * jetDensity B γ (U + (t * (a/z)) • V)) := by
  rw [mix_data B γ U V ha hz ht, scaleValue]
  dsimp only
  rw [scaledDensity_smul _ _ _ (by positivity), inv_pow, div_inv_eq_mul, mul_pow]
  ring

theorem integral_scale (ha : 0 < a) (hz : 0 < z) :
    (∫ t in Ioi (0 : ℝ), a^(n+1) * jetDensity B γ (U + (t * (a/z)) • V)) =
      a^n * ∫ t in Ioi (0 : ℝ), z * jetDensity B γ (U + t • V) := by
  have h := integral_comp_mul_right_Ioi (fun t : ℝ => jetDensity B γ (U + t • V)) 0
    (div_pos ha hz)
  rw [zero_mul, smul_eq_mul] at h
  rw [integral_const_mul, integral_const_mul, h, pow_succ]
  field_simp

end Ray
end KneserPoulsen
