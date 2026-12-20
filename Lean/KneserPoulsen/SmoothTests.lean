module

public import KneserPoulsen.MainTheorems
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

/-!
# §8.3. Detecting the order of full measures

An ambient smooth function can have any prescribed open support. Taking
powers of its complement provides bounded tests converging pointwise to
the indicator. No density with respect to surface area is assumed here.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

/-- Nonnegative restrictions of smooth functions on the ambient space. -/
def SmoothTest (ψ : C(Sphere n, ℝ)) : Prop :=
  (∀ θ, 0 ≤ ψ θ) ∧ ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
    ContDiff ℝ ∞ f ∧ ∀ θ, ψ θ = f θ.val

theorem smoothTests_of_open {U : Set (Sphere n)} (hU : IsOpen U) :
    ∃ ψ : ℕ → C(Sphere n, ℝ), (∀ k, SmoothTest (ψ k)) ∧
      (∀ k θ, ψ k θ ≤ 1) ∧ ∀ θ,
        Tendsto (fun k => ψ k θ) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) θ)) := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨f, hs, hf, hb⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  have h (θ : Sphere n) : f θ.val ∈ Icc 0 1 := hb (mem_range_self _)
  let g := fun (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) => 1 - (1 - f x) ^ k
  have hg (k : ℕ) : ContDiff ℝ ∞ (g k) :=
    contDiff_const.sub ((contDiff_const.sub hf).pow k)
  let ψ : ℕ → C(Sphere n, ℝ) := fun k =>
    ⟨fun θ => g k θ.val, (hg k).continuous.comp continuous_subtypeVal⟩
  refine ⟨ψ, fun k => ⟨?_, g k, hg k, fun _ => rfl⟩, ?_, ?_⟩
  · intro θ
    exact sub_nonneg.mpr
      (pow_le_one₀ (sub_nonneg.mpr (h θ).2) (sub_le_self _ (h θ).1))
  · intro k θ
    exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr (h θ).2) k)
  · intro θ
    by_cases hv : θ.val ∈ V
    · rw [indicator_of_mem (show θ ∈ Subtype.val ⁻¹' V from hv)]
      rw [← hs, Function.mem_support] at hv
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr (h θ).2) (sub_lt_self 1 (lt_of_le_of_ne (h θ).1 (Ne.symm hv)))
      simpa [ψ, g] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    · rw [indicator_of_notMem (show θ ∉ Subtype.val ⁻¹' V from hv)]
      rw [← hs, Function.mem_support, not_not] at hv
      simp [ψ, g, hv]

theorem measure_le_of_smoothTests {μ ν : Measure (Sphere n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (htest : ∀ ψ, SmoothTest ψ → (∫ θ, ψ θ ∂μ) ≤ ∫ θ, ψ θ ∂ν) : μ ≤ ν := by
  have hle {U : Set (Sphere n)} (hU : IsOpen U) : μ U ≤ ν U := by
    obtain ⟨ψ, hψ, hb, ht⟩ := smoothTests_of_open hU
    have hlim (m : Measure (Sphere n)) [IsFiniteMeasure m] :
        Tendsto (fun k => ∫ θ, ψ k θ ∂m) atTop (𝓝 (m U).toReal) := by
      have h := tendsto_integral_of_dominated_convergence (μ := m)
        (F := fun k => ψ k) (f := U.indicator (fun _ => (1 : ℝ))) (fun _ => (1 : ℝ))
        (fun k => (ψ k).continuous.aestronglyMeasurable) (integrable_const _)
        (fun k => Eventually.of_forall (fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg ((hψ k).1 θ)]
          exact hb k θ)) (Eventually.of_forall ht)
      simpa [integral_indicator_const _ hU.measurableSet, Measure.real] using h
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top ν _)).mp
      (le_of_tendsto_of_tendsto (hlim μ) (hlim ν)
        (Eventually.of_forall (fun k => htest _ (hψ k))))
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [s.measure_eq_iInf_isOpen ν]
  exact le_iInf fun U => le_iInf fun h => le_iInf fun hU =>
    (measure_mono h).trans (hle hU)

theorem positive_integral_of_nonzero {μ : Measure (Sphere n)} [IsFiniteMeasure μ]
    (hm : μ ≠ 0) {z : C(Sphere n, ℝ)} (hz : ∀ θ, 0 < z θ) :
    0 < ∫ θ, z θ ∂μ := by
  have hi : Integrable z μ :=
    z.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hz θ).le) hi,
    show Function.support z = univ from eq_univ_of_forall (fun θ => (hz θ).ne')]
  exact pos_of_ne_zero (fun h => hm (Measure.measure_univ_eq_zero.mp h))

end KneserPoulsen
