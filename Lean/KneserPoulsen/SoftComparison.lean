module

public import KneserPoulsen.TrialHeight
public import KneserPoulsen.LocalCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §9. Conditional proof of Proposition 9.1 and specialization to §10

AdmissibleHeights and TrialConditions collect the hypotheses used in the
observer estimate. HeightTheory constructs them from the threshold and
variation results.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen

variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

namespace Hyperbolic

/-- Proposition 9.1 given the height theory and the local variational data.
There is no estimate on the number or separation of the observed points. -/
theorem soft_comparison (hn : 0 < n) {a : C(Sphere n, ℝ)}
    {Q : C(Sphere n, EuclideanSpace ℝ (Fin (n + 1)))} {α β δ ρ : ℝ}
    (hρ : 0 < ρ) (hα : α < β) (hβ : β < 1) (hδ : 0 ≤ δ)
    (hallow : δ ≤ (β - α) / (Real.exp ρ * Real.cosh ρ))
    (P : AdmissibleHeights n) (ha : a ∈ P.admissible)
    (hq : ∀ θ, ‖Q θ‖ ^ 2 = 1 + a θ ^ 2)
    (ht : TrialConditions P a Q α β δ) (p : ι → Sphere n) :
    softAverage n (fun i ω => obstacle a Q (Real.sinh ρ • ω.val) (p i)) ≤
      P.B a + Lift.errorCoefficient n α ρ * δ := by
  let F := fun v => P.value (obstacleHeight a Q v)
  have hc := continuous_obstacle a.continuous Q.continuous
  have hF : Continuous F := P.continuous_value (X := obstacle a Q) hc
  have hC := mul_nonneg (laplaceConstant_pos n (hα.trans hβ) ρ).le hδ
  have hs (v) (hv : ‖v‖ < Real.sinh ρ) : UpperTrace F v (laplaceConstant n α ρ * δ) :=
    upperTrace_of_trial ht hv.le hq (hα.trans hβ) hδ hallow
  have h0 : F 0 ≤ P.B a := by
    change P.value (obstacle a Q 0) ≤ _
    rw [obstacle_zero]
    exact P.value_le a.continuous (s := a) ⟨ha, fun _ => le_rfl⟩
  have he : Lift.errorCoefficient n α ρ * δ =
      laplaceConstant n α ρ * δ / ((n : ℝ) + 1) * (Real.cosh ρ - 1) := by
    unfold Lift.errorCoefficient laplaceConstant weightConstant
    ring
  rw [he]
  refine softAverage_le hn hρ hC hF hs _ ?_ ?_ h0
  · intro i
    have hi : Continuous (fun ω : Sphere n => (Real.sinh ρ • ω.val, p i)) :=
      (continuous_subtypeVal.const_smul (Real.sinh ρ)).prodMk (continuous_const (y := p i))
    exact (hc.comp hi).measurable
  · intro θ i
    exact P.fraction_le_value hn (obstacleHeight a Q (Real.sinh ρ • θ.val)).continuous (p i)

end Hyperbolic

namespace Lift

open Hyperbolic

/-- The lifted cap height from §10.3 as a continuous function on the sphere. -/
def height {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : RegularSupport u) (k : ℕ) :
    C(Sphere n, ℝ) where
  toFun θ := a k (u θ.val)
  continuous_toFun := by
    have h : Continuous (fun θ : Sphere n => u θ.val) :=
      hu.lipschitz.continuous.comp continuous_subtypeVal
    have hr (θ : Sphere n) : r k (u θ.val) ≠ 0 :=
      (r_pos k ((hu.abs_le _).trans_eq (norm_eq_of_mem_sphere θ))).ne'
    have hz : Continuous (fun θ : Sphere n => Z k (u θ.val)) := by
      have hu' : Continuous (fun θ : Sphere n => Lift.u k (u θ.val)) := continuous_const.mul h
      exact hu'.div (continuous_const.sub (hu'.pow 2)).sqrt hr
    exact hz.add (((hz.pow 2).div_const _).mul
      (Real.smoothTransition.continuous.comp ((hz.div_const _).sub continuous_const)))

def center {f : Sphere n → Sphere n} (hf : Continuous f) (a : C(Sphere n, ℝ)) :
    C(Sphere n, EuclideanSpace ℝ (Fin (n + 1))) where
  toFun θ := Real.sqrt (1 + a θ ^ 2) • (f θ).val
  continuous_toFun := (continuous_const.add (a.continuous.pow 2)).sqrt.smul
    (continuous_subtypeVal.comp hf)

theorem center_norm_sq {f : Sphere n → Sphere n} (hf : Continuous f)
    (a : C(Sphere n, ℝ)) (θ : Sphere n) : ‖center hf a θ‖ ^ 2 = 1 + a θ ^ 2 := by
  change ‖Real.sqrt (1 + a θ ^ 2) • (f θ).val‖ ^ 2 = _
  rw [norm_smul_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere, mul_one,
    Real.sq_sqrt (by positivity)]

theorem obstacle_eq_X {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : RegularSupport u)
    {f : Sphere n → Sphere n} (hf : Continuous f) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (p ω : Sphere n) :
    obstacle (height hu k) (center hf (height hu k)) (Real.sinh ρ • ω.val) p =
      X k ρ (u p.val) ⟪(f p).val, ω.val⟫ := by
  have hb : ‖Real.sinh ρ • ω.val‖ = Real.sinh ρ := by
    rw [norm_smul_of_nonneg (Real.sinh_pos_iff.mpr hρ).le, norm_eq_of_mem_sphere, mul_one]
  rw [obstacle, κ_boundary hb]
  change Real.cosh ρ * a k (u p.val) -
    ⟪Real.sinh ρ • ω.val, Real.sqrt (1 + a k (u p.val) ^ 2) • (f p).val⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, X, mul_assoc]

end Lift

open Hyperbolic

/-- Remaining geometric tasks for the data obtained by smoothing and
lifting. The parameters α, β are fixed before the shrinkage sequence. -/
def VariationalInputs (n : ℕ) : Prop :=
  ∀ (f : Sphere n → Sphere n), SmoothOnSphere f → ∀ hf : LipschitzWith 1 f,
  ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hu : RegularSupport u), SupportGap n u →
  ∃ old new : ℕ → Sphere n → ℝ, Lift.LocalCost (fun θ => u θ.val) old new ∧
    ∃ α β : ℝ, α < β ∧ β < 1 ∧ ∀ᶠ k in atTop, ∃ P : AdmissibleHeights n,
      Lift.height hu k ∈ P.admissible ∧ P.B (Lift.height hu k) = Lift.cost new k ∧
      TrialConditions P (Lift.height hu k) (Lift.center hf.continuous (Lift.height hu k))
        α β (Lift.δ k)

theorem localComparison_of_variationalInputs (hn : 0 < n) (hs : VariationalInputs n) :
    LocalComparison n := by
  intro f hf hl u hu hg
  obtain ⟨old, new, hcost, α, β, hα, hβ, hdata⟩ := hs f hf hl u hu hg
  refine ⟨old, new, hcost, ?_⟩
  intro ι _ _ p _
  refine ⟨α, β, hα, hβ, fun ρ hρ => ?_⟩
  filter_upwards [hdata] with k hk
  obtain ⟨P, ha, hB, ht⟩ := hk
  intro hallow
  have h := soft_comparison hn hρ hα hβ (Lift.δ_pos k).le hallow P ha
    (Lift.center_norm_sq hl.continuous _) ht p
  simp only [Lift.obstacle_eq_X hu hl.continuous k hρ, hB] at h
  exact h

theorem both_of_variationalInputs (hs : ∀ n : ℕ, 2 ≤ n → VariationalInputs n) :
    TheoremA ∧ TheoremB :=
  both_of_localComparison fun n hn => localComparison_of_variationalInputs (by omega) (hs n hn)

end KneserPoulsen
