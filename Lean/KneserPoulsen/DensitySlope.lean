module

public import KneserPoulsen.BoundSamples

/-!
Pointwise uniform control of mixed variations, including the dilation direction.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

variable {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n} {L α β ρ : ℝ}


namespace DensitySamples

variable {R K r : ℝ} {b : HeightJet n}

def shift (n : ℕ) (R K L : ℝ) := 2 * L * (6 * radius n R K) + 1

theorem shift_pos (n : ℕ) (hR : 0 ≤ R) (hK : 0 ≤ K) (hL : 0 ≤ L) :
    0 < shift n R K L := by unfold shift radius; positivity

theorem derivative_bound (hn : 2 ≤ n) (R K L a : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {u b v w : HeightJet n},
    0 < γ → u ∈ admissibleJets B γ 0 → ‖u.1‖ ≤ R →
    jetMatrix B v = jetLength v.1 • (identityDirection n).1 → jetLength v.1 ≤ L →
    jetSize B b ≤ K → jetSize B w ≤ K →
    |jetLinearization B γ (u+b) (a • (u+b)+w)| ≤
      C * jetDensity B γ (u+shift n R K L • v) := by
  let r := shift n R K L
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Data n) (size n R K L r)).exists_bound_of_continuousOn
    (continuous_initial a).continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro B γ u b v w hγ hu hx hv hl hb hw
  have hr := shift_pos n ((norm_nonneg _).trans hx) ((jetSize_nonneg _ _).trans hw)
    ((jetLength_pos _).le.trans hl)
  have hq := ((strictJets_iff hγ le_rfl).mp (strict_ambient_shift hn hu hv hr)).2
  have he := hC _ (data_bound hn hγ hu hx hv hl hb hw (lt_add_one _))
  rw [Real.norm_eq_abs] at he
  rw [change_eq B γ hq,abs_mul,abs_of_pos hq,mul_comm]
  exact mul_le_mul_of_nonneg_right (he.trans ((le_abs_self C).trans (lt_add_one _).le)) hq.le

theorem slope_bound (hn : 2 ≤ n) (R K L a : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ {B : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {u b v w : HeightJet n},
    0 < γ → u ∈ admissibleJets B γ 0 → ‖u.1‖ ≤ R →
    jetMatrix B v = jetLength v.1 • (identityDirection n).1 → jetLength v.1 ≤ L →
    jetSize B b ≤ K → jetSize B w ≤ K →
    |(jetDensity B γ (u+b+t • (a • (u+b)+w)) - jetDensity B γ (u+b))/t -
      jetLinearization B γ (u+b) (a • (u+b)+w)| ≤
      ε * jetDensity B γ (u+shift n R K L • v) := by
  let r := shift n R K L
  filter_upwards [uniform_slope a (isCompact_closedBall (0 : Data n) (size n R K L r)) hε]
    with t ht B γ u b v w hγ hu hx hv hl hb hw
  have hr := shift_pos n ((norm_nonneg _).trans hx) ((jetSize_nonneg _ _).trans hw)
    ((jetLength_pos _).le.trans hl)
  have hq := ((strictJets_iff hγ le_rfl).mp (strict_ambient_shift hn hu hv hr)).2
  have he := ht.2 _ (data_bound hn hγ hu hx hv hl hb hw (lt_add_one _))
  have h0 := density_eq B γ hq (u+b) w a 0 (by simp)
  rw [zero_smul,add_zero] at h0
  rw [change_eq B γ hq,density_eq B γ hq _ _ _ _ ht.1,h0,← mul_sub,mul_div_assoc,
    ← mul_sub,abs_mul,abs_of_pos hq,mul_comm]
  exact mul_le_mul_of_nonneg_right he hq.le

end DensitySamples
end KneserPoulsen
