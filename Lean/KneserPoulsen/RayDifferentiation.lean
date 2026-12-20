module

public import KneserPoulsen.RayPrimitive
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Differentiation of the compactified integral

On a closed parameter ball contained in d > |l| the derivative is
continuous on a compact product and has a common integrable bound.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

variable {a x y l r b : ℝ}

open MeasureTheory

theorem parameter_neighborhood (h : |l| < d) (b : ℝ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), |l+b*a| < d+a := by
  have h₁ : Continuous (fun a : ℝ => |l+b*a|) := by fun_prop
  have h₂ : Continuous (fun a : ℝ => d+a) := by fun_prop
  exact (h₁.tendsto _).eventually_lt (h₂.tendsto _) (by simpa)

theorem compact_param_bound (n : ℕ) (b : ℝ) (h : |l| < d) :
    ∃ s ∈ 𝓝 (0 : ℝ), ∃ M : ℝ, ∀ a ∈ s, |l+b*a| < d+a ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ‖-(2*(n+1 : ℕ)+1 : ℝ) * compactIntegrand (n+1) (d+a) (l+b*a) b t‖ ≤ M := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (parameter_neighborhood h b)
  let s := Metric.closedBall (0 : ℝ) r
  have hc : ContinuousOn (fun z : ℝ × ℝ =>
      -(2*(n+1 : ℕ)+1 : ℝ) * compactIntegrand (n+1) (d+z.1) (l+b*z.1) b z.2)
      (s ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (compactIntegrand_continuousOn (n+1)
      (continuous_const.add continuous_fst)
      (continuous_const.add (continuous_const.mul continuous_fst)) continuous_const continuous_snd
      (fun _ hz => hs hz.1) (fun _ hz => hz.2))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall _ _).prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨s, Metric.closedBall_mem_nhds _ hr, M, fun a ha => ⟨hs ha, fun t ht =>
    hM (a, t) ⟨ha, ht⟩⟩⟩

theorem compact_integral_deriv (n : ℕ) (b : ℝ) (h : |l| < d) :
    HasDerivAt (fun a : ℝ => ∫ t in (0 : ℝ)..1, compactIntegrand n (d+a) (l+b*a) b t)
      (-(2*(n+1 : ℕ)+1 : ℝ) * ∫ t in (0 : ℝ)..1, compactIntegrand (n+1) d l b t) 0 := by
  let F := fun a => compactIntegrand n (d+a) (l+b*a) b
  let G := fun a t => -(2*(n+1 : ℕ)+1 : ℝ) * compactIntegrand (n+1) (d+a) (l+b*a) b t
  obtain ⟨s, hs, M, hm⟩ := compact_param_bound n b h
  have hf : ∀ᶠ a in 𝓝 (0 : ℝ), AEStronglyMeasurable (F a) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [hs] with a ha
    exact (intervalIntegrable_iff.mp (compactIntegrable n b (hm a ha).1)).aestronglyMeasurable
  have hi : IntervalIntegrable (F 0) volume 0 1 := by simpa [F] using compactIntegrable n b h
  have hg : IntervalIntegrable (G 0) volume 0 1 := by
    simpa [G] using (compactIntegrable (n+1) b h).const_mul (-(2*(n+1 : ℕ)+1 : ℝ))
  have ht : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => M) hs hf hi (intervalIntegrable_iff.mp hg).aestronglyMeasurable
    (Eventually.of_forall fun t ht' a ha => (hm a ha).2 t (ht ht'))
    intervalIntegrable_const
    (Eventually.of_forall fun t ht' a ha => compactIntegrand_deriv n d l b
      (hm a ha).1 (ht ht'))).2
  simpa only [F, G, mul_zero, add_zero, intervalIntegral.integral_const_mul] using hd

end Ray
end KneserPoulsen
