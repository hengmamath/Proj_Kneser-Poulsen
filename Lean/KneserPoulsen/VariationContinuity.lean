module

public import KneserPoulsen.CostLipschitz

/-!
§5. First variation as a uniform limit of difference quotients

This step proves continuity in the uniform topology of the underlying
heights for every fixed smooth perturbation and smooth test function.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

open MeasureTheory

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]

open Metric

variable {u v : C(Sphere n, ℝ)}

theorem quotient_limit (hl : P.LinearHeights) (h : P.LineVariation m) (R : ℝ)
    (hu : u ∈ P.smooth) (hv : v ∈ P.smooth) :
    TendstoUniformlyOn
      (fun t : ℝ => fun s => (P.smoothCost m (s+u) - P.smoothCost m (s+(u+t • v))) / t)
      (fun s => P.oneForm m (s+u) v) (𝓝[>] 0) (P.ballClass R) := by
  obtain ⟨C,hC,hb⟩ := P.perturbed_variation m hl h R hu hv
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  have ht : Tendsto (fun t : ℝ => C * ‖v‖ * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        (continuous_const.mul continuous_id).continuousAt.tendsto :
        Tendsto (fun t : ℝ => C * ‖v‖ * t) (𝓝[>] 0) (𝓝 (C * ‖v‖ * 0)))
  filter_upwards [ht.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t h₁ h₂ h₃
  intro f hf
  obtain ⟨hf,hf'⟩ := P.ballClass_iff.mp hf
  obtain ⟨r,hr,he⟩ := P.cost_quotient m hl h hf hu hv (show 0 < t from h₂)
  rw [he, Real.dist_eq, abs_sub_comm]
  have hr' : |r| ≤ t := (abs_of_pos hr.1).trans_le hr.2.le
  exact (hb _ hf hf' _ (hr'.trans (le_of_lt h₃)) v).2.trans_lt
    ((mul_le_mul_of_nonneg_left hr' (by positivity)).trans_lt h₁)

theorem oneForm_uniform (hl : P.LinearHeights) (h : P.LineVariation m) (R : ℝ)
    (hu : u ∈ P.smooth) (hv : v ∈ P.smooth) :
    UniformContinuousOn (fun s => P.oneForm m (s+u) v) (P.ballClass R) := by
  apply (P.quotient_limit m hl h R hu hv).uniformContinuousOn
  refine Frequently.of_forall fun t => ?_
  obtain ⟨_,hf⟩ := P.cost_lipschitz m hl h R hu
  obtain ⟨_,hg⟩ := P.cost_lipschitz m hl h R (hl.line _ hu _ hv t)
  have ht : UniformContinuous (fun x : ℝ => x / t) := by
    simp_rw [div_eq_inv_mul]
    exact uniformContinuous_const_smul (M := ℝ) (X := ℝ) t⁻¹
  exact ht.comp_uniformContinuousOn (hf.sub hg).uniformContinuousOn

def RegularOnShifts (F : C(Sphere n, ℝ) → ℝ) : Prop :=
  ∀ u ∈ P.smooth, ∀ R : ℝ, UniformContinuousOn (fun s => F (s+u)) (P.ballClass R)

theorem cost_regular (hl : P.LinearHeights) (h : P.LineVariation m) :
    P.RegularOnShifts (P.smoothCost m) := by
  intro u hu R
  obtain ⟨_,hf⟩ := P.cost_lipschitz m hl h R hu
  exact hf.uniformContinuousOn

theorem variation_regular (hl : P.LinearHeights) (h : P.LineVariation m) (hv : v ∈ P.smooth) :
    P.RegularOnShifts (fun s => P.oneForm m s v) :=
  fun _ hu R => P.oneForm_uniform m hl h R hu hv

theorem mass_regular (hl : P.LinearHeights) (h : P.LineVariation m) :
    P.RegularOnShifts (P.smoothMass m) :=
  P.variation_regular m hl h P.z_smooth

end SmoothShifts
end KneserPoulsen
