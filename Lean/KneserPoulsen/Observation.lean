module

public import KneserPoulsen.Lift
public import KneserPoulsen.SupportComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §§9–10. From the soft estimate to the comparison of open unions

We fix a positive margin in the cap thresholds. For any nonpositive M, a
single observation radius suffices to make one endpoint at most M at every
covered direction. The radius is chosen before taking the shrinkage limit.
Then send M to minus infinity and remove the margin by continuity from below.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace KneserPoulsen

namespace Lift

/-- The allowed error in Proposition 9.1 is eventually respected at each
fixed radius, without a uniform-in-radius hypothesis. -/
theorem eventually_allowed {α β : ℝ} (h : α < β) (ρ : ℝ) :
    ∀ᶠ k in atTop, δ k ≤ (β - α) / (Real.exp ρ * Real.cosh ρ) :=
  tendsto_δ.eventually (ge_mem_nhds (div_pos (sub_pos.mpr h)
    (mul_pos (Real.exp_pos _) (Real.cosh_pos _))))

/-- A uniform endpoint estimate. No bound away from one in the denominator
is required once the numerator is nonpositive. -/
theorem observation_radius {d M : ℝ} (hd : 0 < d) (hM : M ≤ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, ∀ v y : ℝ,
      |v| ≤ 1 → Z k v ≤ L k → v + d < y → X k ρ v y ≤ M := by
  let ρ := (1 - M) / (d / 2)
  have hρ : 0 < ρ := div_pos (by linarith) (half_pos hd)
  have heq : ρ * (d / 2) = 1 - M := div_mul_cancel₀ _ (half_pos hd).ne'
  have hs := Real.self_le_sinh_iff.mpr hρ.le
  have he : Real.exp (-ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [tendsto_ε.eventually (ge_mem_nhds (half_pos hd))] with k hk
  intro v y hv hz hy
  have hdiff : d / 2 ≤ y - u k v := by
    have hv' := (abs_le.mp hv).1
    unfold u
    nlinarith [mul_nonneg (ε_pos k).le (show 0 ≤ v + 1 by linarith)]
  have h₁ : Real.exp (-ρ) * u k v ≤ 1 :=
    (mul_le_of_le_one_right (Real.exp_pos _).le (abs_lt.mp (abs_u_lt k hv)).2.le).trans he
  have h₂ : 1 - M ≤ Real.sinh ρ * (y - u k v) :=
    heq.symm.trans_le (mul_le_mul hs hdiff (half_pos hd).le (hρ.le.trans hs))
  rw [← Real.cosh_sub_sinh] at h₁
  rw [X_eq hv hz, div_le_iff₀ (r_pos k hv)]
  have hmr : M ≤ M * r k v := by nlinarith [r_le k v]
  linarith

def endpoints {n : ℕ} {ι : Type} (q : ι → Sphere n) (v : ι → ℝ) (k : ℕ) (ρ : ℝ)
    (i : ι) (ω : Sphere n) : ℝ := X k ρ (v i) ⟪(q i).val, ω.val⟫

theorem measurable_endpoints {n : ℕ} {ι : Type} (q : ι → Sphere n)
    (v : ι → ℝ) (k : ℕ) (ρ : ℝ) (i : ι) : Measurable (endpoints q v k ρ i) := by
  unfold endpoints X
  exact (continuous_const.sub (continuous_const.mul
    (continuous_const.inner continuous_subtypeVal))).measurable

/-- The coefficient in the soft estimate, including the factor after δ. -/
def errorCoefficient (n : ℕ) (α ρ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 * n + 2) / (1 - α) *
    (1 + Real.exp (2 * ρ) * Real.cosh ρ ^ 2)) / ((n : ℝ) + 1) * (Real.cosh ρ - 1)

/-- The part of Proposition 9.1 needed on the lifted data. The family need
only satisfy the estimate for all sufficiently small shrinkages, and the
threshold for this is permitted to depend on the radius. -/
def SoftEstimate {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (q : ι → Sphere n) (v : ι → ℝ) (B : ℕ → ℝ) : Prop :=
  ∃ α β : ℝ, α < β ∧ β < 1 ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ k in atTop,
    δ k ≤ (β - α) / (Real.exp ρ * Real.cosh ρ) →
    softAverage n (endpoints q v k ρ) ≤ B k + errorCoefficient n α ρ * δ k

theorem area_of_softEstimate {n : ℕ} (hn : 0 < n) {ι : Type} [Fintype ι] [Nonempty ι]
    (q : ι → Sphere n) (v : ι → ℝ) (hv : ∀ i, |v i| < 1)
    {B : ℕ → ℝ} {S : Set (Sphere n)}
    (hB : Tendsto B atTop (𝓝 ((area n).real S / (area n).real univ)))
    (hs : SoftEstimate q v B) :
    area n (⋃ i, openCap (q i) (v i)) ≤ area n S := by
  obtain ⟨α, β, hα, _, hsoft⟩ := hs
  have hz : ∀ᶠ k in atTop, ∀ i, Z k (v i) < L k :=
    eventually_all.mpr fun i => eventually_Z_lt (hv i)
  rw [area_openUnion q v]
  refine iSup_le fun j => ?_
  let d : ℝ := 1 / ((j : ℝ) + 1)
  have hd : 0 < d := by unfold d; positivity
  let U := ⋃ i, openCap (q i) (v i + d)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ => measurable_openCap _ _
  have hbound (M : ℝ) (hM : M ≤ 0) :
      (area n).real U * capFraction n M / (area n).real univ ≤
        (area n).real S / (area n).real univ := by
    obtain ⟨ρ, hρ, hobs⟩ := observation_radius hd hM
    have hlim := hB.add (tendsto_δ.const_mul (errorCoefficient n α ρ))
    rw [mul_zero, add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [hsoft ρ hρ, eventually_allowed hα ρ, hz, hobs] with k hk hk' hz' hobs'
    refine le_trans ?_ (hk hk')
    apply area_mul_capFraction_le hn _ (measurable_endpoints _ _ _ _) hU
    intro ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.mp hω
    exact ⟨i, hobs' _ _ (hv i).le (hz' i).le hi⟩
  have hlim := ((tendsto_capFraction_atBot hn).const_mul ((area n).real U)).div_const
    ((area n).real univ)
  rw [mul_one] at hlim
  have hreal := le_of_tendsto hlim (show ∀ᶠ M in atBot,
      (area n).real U * capFraction n M / (area n).real univ ≤
        (area n).real S / (area n).real univ from
    (eventually_le_atBot (0 : ℝ)).mono hbound)
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((div_le_div_iff_of_pos_right (area_univ_pos n)).mp hreal)

end Lift

/-- Two remaining requirements on the regularized geometry, distinguished
from the passage to the limits. -/
def LiftComparison (n : ℕ) : Prop :=
  ∀ (f : Sphere n → Sphere n), SmoothOnSphere f → LipschitzWith 1 f →
    ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ), RegularSupport u → SupportGap n u →
    ∃ B : ℕ → ℝ, Tendsto B atTop
      (𝓝 ((area n).real {θ : Sphere n | u θ.val < 1} / (area n).real univ)) ∧
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Sphere n), (∀ i, u (p i).val < 1) →
      Lift.SoftEstimate (fun i => f (p i)) (fun i => u (p i).val) B

theorem supportComparison_of_liftComparison {n : ℕ} (hn : 0 < n) (hs : LiftComparison n) :
    SupportComparison n := by
  intro f hf hl u hu hg ι _ _ p hp
  obtain ⟨B, hB, hsoft⟩ := hs f hf hl u hu hg
  exact Lift.area_of_softEstimate hn (fun i => f (p i)) (fun i => u (p i).val)
    (fun i => abs_lt.mpr ⟨hg.lower (p i), hp i⟩) hB (hsoft ι p hp)

theorem both_of_liftComparison (hs : ∀ n : ℕ, 2 ≤ n → LiftComparison n) :
    TheoremA ∧ TheoremB :=
  both_of_supportComparison fun n hn => supportComparison_of_liftComparison
    (by omega) (hs n hn)

end KneserPoulsen
