module

public import KneserPoulsen.TwoBound

/-!
Monotonicity on a line for which the Hessian may fail to exist at the origin.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

variable [FiniteDimensional ℝ E] {K δ : ℝ}

omit [FiniteDimensional ℝ E] in
theorem monotone_line {x v : E} (hv : v ≠ 0) {g d : ℝ → ℝ} (hc : Continuous g)
    (hd : ∀ t, x + t • v ≠ 0 → HasDerivAt g (d t) t)
    (hn : ∀ t, x + t • v ≠ 0 → 0 ≤ d t) : Monotone g := by
  have hm {S : Set ℝ} (hS : Convex ℝ S) (h : ∀ t ∈ interior S, x + t • v ≠ 0) :
      MonotoneOn g S :=
    monotoneOn_of_hasDerivWithinAt_nonneg hS hc.continuousOn
      (fun t ht => (hd t (h t ht)).hasDerivWithinAt) (fun t ht => hn t (h t ht))
  by_cases he : ∃ t : ℝ, x + t • v = 0
  · obtain ⟨r,hr⟩ := he
    have h (t : ℝ) (ht : t ≠ r) : x + t • v ≠ 0 := by
      intro h
      exact ht (smul_left_injective ℝ hv (add_left_cancel (h.trans hr.symm)))
    have hl := hm (convex_Iic r) (by rw [interior_Iic];exact fun t ht => h t (ne_of_lt ht))
    have hu := hm (convex_Ici r) (by rw [interior_Ici];exact fun t ht => h t (ne_of_gt ht))
    intro a b hab
    rcases le_total r a with h₁|h₁
    · exact hu h₁ (h₁.trans hab) hab
    rcases le_total b r with h₂|h₂
    · exact hl (hab.trans h₂) h₂ hab
    exact (hl h₁ le_rfl h₁).trans (hu le_rfl h₂ h₂)
  exact fun a b hab => hm convex_univ (fun t _ ht => he ⟨t,ht⟩) (mem_univ _) (mem_univ _) hab

namespace TwoBound

variable (h : TwoBound H K)
include h

theorem slope_mono (x v : E) :
    Monotone (fun t : ℝ => ⟪gradient H (x + t • v),v⟫ + K * ‖v‖^2 * t) := by
  by_cases hv : v = 0
  · simp [hv,monotone_const]
  let d := fun t : ℝ => ⟪fderiv ℝ (gradient H) (x + t • v) v,v⟫ + K * ‖v‖^2
  apply monotone_line (x := x) (d := d) hv
  · exact ((h.gradient_continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))).inner continuous_const).add
        (continuous_const.mul continuous_id)
  · intro t ht
    have hline : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hg := ((smooth_gradient_at (h.smooth _ ht)).differentiableAt (by simp)).hasFDerivAt
    have h₁ := (hg.comp_hasDerivAt t hline).inner ℝ (hasDerivAt_const t v)
    have h₂ := (hasDerivAt_id' t).const_mul (K * ‖v‖^2)
    simpa only [d,inner_zero_right,zero_add,mul_one,Function.comp_def] using! h₁.add h₂
  exact fun t ht => by dsimp [d];linarith [h.second_bound ht v]

end TwoBound
end Radial
end KneserPoulsen
