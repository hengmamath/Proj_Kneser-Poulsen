module

public import KneserPoulsen.MainTheorems
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §11.1. Reducing all four comparisons to unions of open caps

Lower the thresholds and use continuity from above. This avoids any appeal to
a boundary null-set result, even when a cap is empty or is the entire sphere.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace KneserPoulsen

/-- The only one of the four claims of Theorem B needed for the reduction. -/
def OpenUnion (n : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p q : ι → Sphere n) (h : ι → ℝ),
    (∀ i j, ⟪(p i).val, (p j).val⟫ ≤ ⟪(q i).val, (q j).val⟫) →
    area n (⋃ i, openCap (q i) (h i)) ≤ area n (⋃ i, openCap (p i) (h i))

variable {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]

theorem measurable_openCap (p : Sphere n) (h : ℝ) : MeasurableSet (openCap p h) :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_subtypeVal)).measurableSet

theorem measurable_closedCap (p : Sphere n) (h : ℝ) : MeasurableSet (closedCap p h) :=
  (isClosed_le continuous_const (continuous_const.inner continuous_subtypeVal)).measurableSet

@[simp] theorem compl_openCap (p : Sphere n) (h : ℝ) :
    (openCap p h)ᶜ = closedCap (-p) (-h) := by
  ext ω
  simp [openCap, closedCap]

@[simp] theorem compl_closedCap (p : Sphere n) (h : ℝ) :
    (closedCap p h)ᶜ = openCap (-p) (-h) := by
  ext ω
  simp [openCap, closedCap]

/-- The finite union commutes with the decreasing intersection here. Finiteness
is used to find a smallest strictly positive gap at an excluded direction. -/
theorem area_closedUnion (p : ι → Sphere n) (h : ι → ℝ) :
    area n (⋃ i, closedCap (p i) (h i)) =
      ⨅ k : ℕ, area n (⋃ i, openCap (p i) (h i - 1 / ((k : ℝ) + 1))) := by
  let U (k : ℕ) := ⋃ i, openCap (p i) (h i - 1 / ((k : ℝ) + 1))
  have hmono : Antitone U := by
    intro k l hkl
    apply iUnion_mono
    intro i ω hω
    have hk : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkl
    have hdiv := one_div_le_one_div_of_le (by positivity) hk
    exact lt_of_le_of_lt (sub_le_sub_left hdiv (h i)) hω
  have heq : (⋃ i, closedCap (p i) (h i)) = ⋂ k, U k := by
    ext ω
    simp only [U, mem_iInter, mem_iUnion, openCap, closedCap, mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩ k
      exact ⟨i, lt_of_lt_of_le (sub_lt_self _ (by positivity)) hi⟩
    · intro hω
      by_contra! hlt
      obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image
        (fun j => h j - ⟪(p j).val, ω.val⟫) Finset.univ_nonempty
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr (hlt i))
      obtain ⟨j, hj⟩ := hω k
      linarith [hi j (Finset.mem_univ j)]
  rw [heq]
  exact hmono.measure_iInter
    (fun _ => (MeasurableSet.iUnion fun _ => measurable_openCap _ _).nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩

theorem OpenUnion.closed (hu : OpenUnion n) (p q : ι → Sphere n) (h : ι → ℝ)
    (hpq : ∀ i j, ⟪(p i).val, (p j).val⟫ ≤ ⟪(q i).val, (q j).val⟫) :
    area n (⋃ i, closedCap (q i) (h i)) ≤ area n (⋃ i, closedCap (p i) (h i)) := by
  rw [area_closedUnion, area_closedUnion]
  exact iInf_mono fun _ => hu ι p q _ hpq

private theorem area_compl_antitone {s t : Set (Sphere n)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hle : area n s ≤ area n t) :
    area n tᶜ ≤ area n sᶜ := by
  rw [measure_compl ht (measure_ne_top _ _), measure_compl hs (measure_ne_top _ _)]
  exact tsub_le_tsub_left hle _

/-- The converse is the first projection. Both intersection inequalities use
the antipodal centers and the opposite thresholds. -/
theorem theoremB_iff_openUnion : TheoremB ↔ ∀ n : ℕ, 2 ≤ n → OpenUnion n := by
  constructor
  · intro hb n hn ι _ _ p q h hpq
    exact (hb n hn ι p q h hpq).1
  · intro hu n hn ι _ _ p q h hpq
    have hneg : ∀ i j, ⟪(-p i).val, (-p j).val⟫ ≤ ⟪(-q i).val, (-q j).val⟫ := by
      simpa using hpq
    refine ⟨hu n hn ι p q h hpq, ?_, (hu n hn).closed p q h hpq, ?_⟩
    · have hh := (hu n hn).closed (fun i => -p i) (fun i => -q i) (fun i => -h i) hneg
      simpa only [compl_iUnion, compl_closedCap, neg_neg] using area_compl_antitone
        (MeasurableSet.iUnion fun _ => measurable_closedCap _ _)
        (MeasurableSet.iUnion fun _ => measurable_closedCap _ _) hh
    · have hh := hu n hn ι (fun i => -p i) (fun i => -q i) (fun i => -h i) hneg
      simpa only [compl_iUnion, compl_openCap, neg_neg] using area_compl_antitone
        (MeasurableSet.iUnion fun _ => measurable_openCap _ _)
        (MeasurableSet.iUnion fun _ => measurable_openCap _ _) hh

end KneserPoulsen
