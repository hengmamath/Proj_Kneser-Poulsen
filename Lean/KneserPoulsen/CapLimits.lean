module

public import KneserPoulsen.Caps
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §11.1. From smooth maps to a finite family

Use a smooth ambient representative near each point of the sphere. Tightening
each threshold before applying the smooth comparison absorbs the error at the
prescribed centers. Continuity from below then gives the exact inequality.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace KneserPoulsen

variable {n : ℕ}

open scoped ContDiff in
/-- A map on the sphere with an ambient representative smooth at all its points. -/
def SmoothOnSphere (f : Sphere n → Sphere n) : Prop :=
  ∃ F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
    ∀ x : Sphere n, ContDiffAt ℝ ∞ F x.val ∧ F x.val = (f x).val

/-- The part of Lemma 10.1 needed in §11.1. -/
def SmoothUnion (n : ℕ) : Prop :=
  ∀ (f : Sphere n → Sphere n), SmoothOnSphere f → LipschitzWith 1 f →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p : ι → Sphere n) (h : ι → ℝ),
    (∀ i, h i ∈ Ioo (-1 : ℝ) 1) →
    area n (⋃ i, openCap (f (p i)) (h i)) ≤ area n (⋃ i, openCap (p i) (h i))

/-- Approximate interpolation, with no distinctness assumption on the inputs. -/
def SmoothApproximation (n : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (p q : ι → Sphere n),
    (∀ i j, ⟪(p i).val, (p j).val⟫ ≤ ⟪(q i).val, (q j).val⟫) →
    ∀ ε : ℝ, 0 < ε → ∃ f : Sphere n → Sphere n, SmoothOnSphere f ∧ LipschitzWith 1 f ∧
      ∀ i, dist (f (p i)) (q i) ≤ ε

theorem abs_inner_le_one (p ω : Sphere n) : |⟪p.val, ω.val⟫| ≤ 1 := by
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm p.val ω.val

variable {ι : Type}

/-- Allow thresholds at least one, which produce empty caps. -/
theorem SmoothUnion.unrestricted [Fintype ι] (hs : SmoothUnion n)
    (f : Sphere n → Sphere n) (hf : SmoothOnSphere f) (hl : LipschitzWith 1 f)
    (p : ι → Sphere n) (h : ι → ℝ) (hh : ∀ i, -1 < h i) :
    area n (⋃ i, openCap (f (p i)) (h i)) ≤ area n (⋃ i, openCap (p i) (h i)) := by
  classical
  let J := {i : ι // h i < 1}
  have hsub : (⋃ i, openCap (f (p i)) (h i)) ⊆ ⋃ j : J, openCap (f (p j.val)) (h j.val) := by
    intro ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.mp hω
    have hi' := lt_of_lt_of_le hi (abs_le.mp (abs_inner_le_one (f (p i)) ω)).2
    exact mem_iUnion.mpr ⟨⟨i, hi'⟩, hi⟩
  refine (measure_mono hsub).trans ?_
  cases isEmpty_or_nonempty J with
  | inl hJ => simp
  | inr hJ =>
    refine (hs f hf hl J (fun j => p j.val) (fun j => h j.val)
      (fun j => ⟨hh j.val, j.property⟩)).trans ?_
    exact measure_mono (iUnion_subset fun j => subset_iUnion (fun i => openCap (p i) (h i)) j.val)

theorem area_openUnion (p : ι → Sphere n) (h : ι → ℝ) :
    area n (⋃ i, openCap (p i) (h i)) =
      ⨆ k : ℕ, area n (⋃ i, openCap (p i) (h i + 1 / ((k : ℝ) + 1))) := by
  let U (k : ℕ) := ⋃ i, openCap (p i) (h i + 1 / ((k : ℝ) + 1))
  have hmono : Monotone U := by
    intro k l hkl
    apply iUnion_mono
    intro i ω hω
    have hk : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hkl
    exact lt_of_le_of_lt (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hk)) hω
  have heq : (⋃ i, openCap (p i) (h i)) = ⋃ k, U k := by
    ext ω
    simp only [U, openCap, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hi)
      exact ⟨k, i, by linarith⟩
    · rintro ⟨k, i, hi⟩
      exact ⟨i, lt_trans (lt_add_of_pos_right _ (by positivity)) hi⟩
  rw [heq]
  exact hmono.measure_iUnion

theorem openUnion_of_approximation (ha : SmoothApproximation n) (hs : SmoothUnion n) :
    OpenUnion n := by
  intro ι _ _ p q h hpq
  by_cases hmin : ∀ i, -1 ≤ h i
  · rw [area_openUnion q h]
    refine iSup_le fun k => ?_
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by unfold ε; positivity
    obtain ⟨f, hf, hl, hclose⟩ := ha ι p q hpq (ε / 2) (by positivity)
    have hmid := hs.unrestricted f hf hl p (fun i => h i + ε / 2) (fun i => by linarith [hmin i])
    refine le_trans ?_ (hmid.trans ?_)
    · apply measure_mono
      apply iUnion_mono
      intro i ω hω
      have hi := (abs_le.mp (abs_real_inner_le_norm ((q i).val - (f (p i)).val) ω.val)).2
      rw [inner_sub_left, norm_eq_of_mem_sphere, mul_one, ← dist_eq_norm_sub, dist_comm] at hi
      change h i + ε < ⟪(q i).val, ω.val⟫ at hω
      change h i + ε / 2 < ⟪(f (p i)).val, ω.val⟫
      have hd : dist (f (p i)).val (q i).val ≤ ε / 2 := hclose i
      linarith
    · apply measure_mono
      apply iUnion_mono
      intro i ω hi
      exact lt_trans (lt_add_of_pos_right _ (half_pos hε)) hi
  · push Not at hmin
    obtain ⟨i, hi⟩ := hmin
    have hall : (⋃ i, openCap (p i) (h i)) = univ :=
      eq_univ_of_forall fun ω => mem_iUnion.mpr
        ⟨i, lt_of_lt_of_le hi (abs_le.mp (abs_inner_le_one (p i) ω)).1⟩
    rw [hall]
    exact measure_mono (subset_univ _)

end KneserPoulsen
