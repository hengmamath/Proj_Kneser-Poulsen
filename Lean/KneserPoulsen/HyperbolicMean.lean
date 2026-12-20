module

public import KneserPoulsen.UpperTrace
public import KneserPoulsen.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §9. Spherical mean from hyperbolic upper supports

The minimum argument is on a compact spatial ball, with time coordinate κ.
The upper trace is only used strictly inside. Uniform finite averaging on
the boundary is replaced by the finite-net argument of FiniteMean.
-/

@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory NormedSpace
open scoped Topology

namespace KneserPoulsen.Hyperbolic

variable {n : ℕ} {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {C ρ : ℝ}

/-- A linear barrier in the time coordinate forces the minimum to the boundary. -/
theorem boundary_minimum (hρ : 0 < ρ) (hC : 0 ≤ C) (hF : Continuous F)
    (h : ∀ v, ‖v‖ < Real.sinh ρ → UpperTrace F v C)
    {c : ℝ} (hc : C / ((n : ℝ) + 1) < c) :
    ∃ θ : Sphere n, F (Real.sinh ρ • θ.val) ≤ F 0 + c * (Real.cosh ρ - 1) := by
  have hs := Real.sinh_pos_iff.mpr hρ
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hp : 0 < c := (div_nonneg hC hn.le).trans_lt hc
  have hcont : Continuous (fun x => F x - c * κ x) :=
    hF.sub (continuous_const.mul continuous_κ)
  have hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ closedBall 0 (Real.sinh ρ) :=
    mem_closedBall_self hs.le
  obtain ⟨v, hv, hm⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0, hz⟩ hcont.continuousOn
  rw [mem_closedBall, dist_zero_right] at hv
  have hbd : ‖v‖ = Real.sinh ρ := by
    refine hv.eq_or_lt.resolve_right fun hi => ?_
    have hnh : closedBall 0 (Real.sinh ρ) ∈ 𝓝 v :=
      mem_of_superset (isOpen_ball.mem_nhds (show v ∈ ball 0 (Real.sinh ρ) by
        rwa [mem_ball, dist_zero_right])) ball_subset_closedBall
    have hle := lower_bound_at_minimum (h v hi) (hm.isLocalMin hnh)
    have hck : c ≤ c * κ v := le_mul_of_one_le_right hp.le (one_le_κ _)
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_left hck hn.le).trans hle)
      (by simpa only [mul_comm c] using (div_lt_iff₀ hn).mp hc)
  have hne : v ≠ 0 := norm_pos_iff.mp (hbd.symm ▸ hs)
  refine ⟨⟨normalize v, mem_sphere_zero_iff_norm.mpr (norm_normalize hne)⟩, ?_⟩
  have he := hm hz
  change F v - c * κ v ≤ F 0 - c * κ 0 at he
  rw [κ_zero, κ_boundary hbd] at he
  change F (Real.sinh ρ • normalize v) ≤ _
  rw [← hbd, norm_smul_normalize]
  linarith

/-- The final mean inequality of Proposition 9.1, conditional only on upper
supports, continuity and the sign of the constants. -/
theorem sphereMean_le (hρ : 0 < ρ) (hC : 0 ≤ C) (hF : Continuous F)
    (h : ∀ v, ‖v‖ < Real.sinh ρ → UpperTrace F v C) :
    sphereMean (fun θ : Sphere n => F (Real.sinh ρ • θ.val)) ≤
      F 0 + C / ((n : ℝ) + 1) * (Real.cosh ρ - 1) := by
  have hbound (c : ℝ) (hc : C / ((n : ℝ) + 1) < c) :
      sphereMean (fun θ : Sphere n => F (Real.sinh ρ • θ.val)) ≤
        F 0 + c * (Real.cosh ρ - 1) := by
    refine sphereMean_le_of_finite_averages
      (show Continuous (fun θ : Sphere n => F (Real.sinh ρ • θ.val)) from
      hF.comp (continuous_subtypeVal.const_smul (Real.sinh ρ))) ?_
    intro ι _ _ R
    let G := fun x => (∑ i, F (R i x)) / (Fintype.card ι : ℝ)
    have hg : Continuous G := (continuous_finsetSum _ fun i _ =>
      hF.comp (R i).continuous).div_const _
    have hup (v) (hv : ‖v‖ < Real.sinh ρ) : UpperTrace G v C :=
      upperTrace_average R fun i => h _ (by rwa [LinearIsometryEquiv.norm_map])
    obtain ⟨θ, hθ⟩ := boundary_minimum hρ hC hg hup hc
    refine ⟨θ, ?_⟩
    have hzero : G 0 = F 0 := by
      simp only [G, map_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]
    rw [hzero] at hθ
    unfold G at hθ
    simp only [map_smul] at hθ
    exact hθ
  have ht : Tendsto (fun c : ℝ => F 0 + c * (Real.cosh ρ - 1))
      (𝓝[>] (C / ((n : ℝ) + 1))) (𝓝 (F 0 + C / ((n : ℝ) + 1) * (Real.cosh ρ - 1))) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
  exact ge_of_tendsto ht (Eventually.mono self_mem_nhdsWithin fun c hc => hbound c hc)

/-- Conversion to the exact normalization in the soft estimate. -/
theorem softAverage_le {ι : Type} [Fintype ι] [Nonempty ι] (hn : 0 < n) (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hF : Continuous F) (h : ∀ v, ‖v‖ < Real.sinh ρ → UpperTrace F v C)
    (X : ι → Sphere n → ℝ) (hX : ∀ i, Measurable (X i))
    (hb : ∀ θ : Sphere n, ∀ i, capFraction n (X i θ) ≤ F (Real.sinh ρ • θ.val))
    {B : ℝ} (h0 : F 0 ≤ B) :
    softAverage n X ≤ B + C / ((n : ℝ) + 1) * (Real.cosh ρ - 1) := by
  refine le_trans ?_ ((sphereMean_le hρ hC hF h).trans (add_le_add h0 le_rfl))
  apply div_le_div_of_nonneg_right _ (area_univ_pos n).le
  apply integral_mono (capMaximum_integrable hn X hX)
    (integrable_sphere (show Continuous (fun θ : Sphere n => F (Real.sinh ρ • θ.val)) from
      hF.comp (continuous_subtypeVal.const_smul (Real.sinh ρ))))
  intro θ
  exact ciSup_le (hb θ)

end KneserPoulsen.Hyperbolic
