module

public import KneserPoulsen.Caps
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §§7, 9 and 10. The normalized cap fraction and its finite maximum

The integrand is exactly the real power in Proposition 9.1. Nonemptiness
of the index type is used for the maximum and its lower bound.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace KneserPoulsen

def capDensity (n : ℕ) (t : ℝ) : ℝ := (1 + t ^ 2) ^ (-((n : ℝ) + 1) / 2)

def capFraction (n : ℕ) (x : ℝ) : ℝ :=
  (∫ t in Ioi x, capDensity n t) / ∫ t, capDensity n t

variable {n : ℕ}

theorem capDensity_pos (n : ℕ) (t : ℝ) : 0 < capDensity n t := by
  unfold capDensity
  positivity

theorem capDensity_integrable (hn : 0 < n) : Integrable (capDensity n) := by
  have h : (Module.finrank ℝ ℝ : ℝ) < (n : ℝ) + 1 := by
    simp only [Module.finrank_self, Nat.cast_one]
    linarith [show (0 : ℝ) < n by exact_mod_cast hn]
  unfold capDensity
  simpa only [Real.norm_eq_abs, sq_abs] using
    (integrable_rpow_neg_one_add_norm_sq (μ := volume) h)

theorem capDensity_mass_pos (hn : 0 < n) : 0 < ∫ t, capDensity n t := by
  apply integral_pos_of_integrable_nonneg_ne_zero _ (capDensity_integrable hn)
    (fun t => (capDensity_pos n t).le) (capDensity_pos n 0).ne'
  unfold capDensity
  exact (continuous_const.add (continuous_id.pow 2)).rpow_const (fun t =>
    Or.inl (show 1 + t ^ 2 ≠ (0 : ℝ) by positivity))

theorem capFraction_nonneg (hn : 0 < n) (x : ℝ) : 0 ≤ capFraction n x :=
  div_nonneg (integral_nonneg fun t => (capDensity_pos n t).le) (capDensity_mass_pos hn).le

theorem capFraction_le_one (hn : 0 < n) (x : ℝ) : capFraction n x ≤ 1 := by
  apply (div_le_one (capDensity_mass_pos hn)).mpr
  exact setIntegral_le_integral (capDensity_integrable hn)
    (Eventually.of_forall fun t => (capDensity_pos n t).le)

theorem capFraction_antitone (hn : 0 < n) : Antitone (capFraction n) := by
  intro x y h
  exact div_le_div_of_nonneg_right
    (setIntegral_mono_set (capDensity_integrable hn).integrableOn
      (Eventually.of_forall fun t => (capDensity_pos n t).le)
      (Eventually.of_forall fun _ ht => Ioi_subset_Ioi h ht)) (capDensity_mass_pos hn).le

theorem tendsto_capFraction_atBot (hn : 0 < n) : Tendsto (capFraction n) atBot (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => ∫ t in Iic x, capDensity n t) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  have h' := ((h.const_sub (∫ t, capDensity n t)).div_const (∫ t, capDensity n t))
  rw [sub_zero, div_self (capDensity_mass_pos hn).ne'] at h'
  refine h'.congr' (Eventually.of_forall fun x => ?_)
  have he := integral_add_compl (measurableSet_Iic (a := x)) (capDensity_integrable hn)
  rw [compl_Iic] at he
  unfold capFraction
  rw [eq_sub_of_add_eq' he]

theorem area_univ_pos (n : ℕ) : 0 < (area n).real univ := by
  have : NeZero (area n) := ⟨Measure.toSphere_ne_zero _⟩
  exact measureReal_univ_pos

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- The left hand side of the soft comparison for given lower endpoints. -/
def softAverage (n : ℕ) (X : ι → Sphere n → ℝ) : ℝ :=
  (∫ ω, ⨆ i, capFraction n (X i ω) ∂area n) / (area n).real univ

theorem capMaximum_nonneg (hn : 0 < n) (X : ι → Sphere n → ℝ) (ω : Sphere n) :
    0 ≤ ⨆ i, capFraction n (X i ω) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (capFraction_nonneg hn (X i ω)).trans (le_ciSup (Finite.bddAbove_range (fun j => capFraction n (X j ω))) i)

theorem capMaximum_integrable (hn : 0 < n) (X : ι → Sphere n → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    Integrable (fun ω => ⨆ i, capFraction n (X i ω)) (area n) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω => ?_)
  · exact (Measurable.iSup fun i => (capFraction_antitone hn).measurable.comp (hX i)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (capMaximum_nonneg hn X ω)]
    exact ciSup_le fun i => capFraction_le_one hn _

/-- A uniform bound on just one endpoint per covered direction suffices. -/
theorem area_mul_capFraction_le (hn : 0 < n) (X : ι → Sphere n → ℝ)
    (hX : ∀ i, Measurable (X i)) {U : Set (Sphere n)} (hU : MeasurableSet U)
    {M : ℝ} (h : ∀ ω ∈ U, ∃ i, X i ω ≤ M) :
    (area n).real U * capFraction n M / (area n).real univ ≤ softAverage n X := by
  apply div_le_div_of_nonneg_right _ (area_univ_pos n).le
  rw [← smul_eq_mul, ← integral_indicator_const _ hU]
  apply integral_mono ((integrable_const _).indicator hU) (capMaximum_integrable hn X hX)
  intro ω
  by_cases hω : ω ∈ U
  · rw [indicator_of_mem hω]
    obtain ⟨i, hi⟩ := h ω hω
    exact (capFraction_antitone hn hi).trans (le_ciSup (Finite.bddAbove_range (fun j => capFraction n (X j ω))) i)
  rw [indicator_of_notMem hω]
  exact capMaximum_nonneg hn X ω

end KneserPoulsen
