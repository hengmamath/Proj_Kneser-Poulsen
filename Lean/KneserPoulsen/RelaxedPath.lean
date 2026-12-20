module

public import KneserPoulsen.GreatestHeight
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# §6.2. The path of greatest heights and its time estimate

A negative relaxation in the level sets simply specifies a positive
margin. Convexity is joint in the height and the relaxation parameter.
-/

@[expose] public section
noncomputable section
open Set Metric
open scoped NNReal

namespace KneserPoulsen

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

structure RelaxedPath (k v : C(X, ℝ)) where
  A : ℝ → Set C(X, ℝ)
  a : ℝ
  b : ℝ
  η : ℝ
  pos : 0 < η
  range : a ≤ b
  below : k ≤ v
  barrier : k ∈ A (a - η)
  monotone : Monotone A
  convex : Convex ℝ {p : C(X, ℝ) × ℝ | p.1 ∈ A p.2}
  compact : ∀ t ∈ Icc a b, ∀ r : ℝ, 0 < r → IsCompact (A t ∩ closedBall 0 r)
  maximum : ∀ t ∈ Icc a b, ∀ u ∈ A t, ∀ w ∈ A t, u ⊔ w ∈ A t

namespace RelaxedPath

variable {k v : C(X, ℝ)} (P : RelaxedPath k v)

theorem barrier_mem {t} (ht : t ∈ Icc P.a P.b) : k ∈ P.A t :=
  P.monotone ((sub_le_self _ P.pos.le).trans ht.1) P.barrier

theorem exists_path : ∃ h : ℝ → C(X, ℝ), ∀ t ∈ Icc P.a P.b, IsGreatest (P.A t ∩ Iic v) (h t) := by
  classical
  have he (t : ℝ) (ht : t ∈ Icc P.a P.b) :=
    exists_greatest_below (P.compact t ht) (P.maximum t ht) (P.barrier_mem ht) P.below
  refine ⟨fun t => if ht : t ∈ Icc P.a P.b then (he t ht).choose else k, ?_⟩
  intro t ht
  dsimp only
  rw [dite_eq_left ht]
  exact (he t ht).choose_spec

def h : ℝ → C(X, ℝ) := P.exists_path.choose

theorem greatest {t} (ht : t ∈ Icc P.a P.b) : IsGreatest (P.A t ∩ Iic v) (P.h t) :=
  P.exists_path.choose_spec t ht

theorem lower {t} (ht : t ∈ Icc P.a P.b) : k ≤ P.h t :=
  (P.greatest ht).2 ⟨P.barrier_mem ht, P.below⟩

theorem upper {t} (ht : t ∈ Icc P.a P.b) : P.h t ≤ v :=
  (P.greatest ht).1.2

theorem path_mono : MonotoneOn P.h (Icc P.a P.b) :=
  fun _ ht _ hu htu => (P.greatest ht).mono (P.greatest hu)
    (inter_subset_inter_left _ (P.monotone htu))

theorem endpoint (hv : v ∈ P.A P.b) : P.h P.b = v := by
  have hg := P.greatest (right_mem_Icc.mpr P.range)
  exact le_antisymm hg.1.2 (hg.2 ⟨hv, mem_Iic.mpr le_rfl⟩)

theorem mixing {t u} (ht : t ∈ Icc P.a P.b) (hu : u ∈ Icc P.a P.b) (htu : t ≤ u) :
    (P.η / (P.η + (u - t))) • P.h u + ((u - t) / (P.η + (u - t))) • k ≤ P.h t := by
  have hη := P.pos
  have hd := sub_nonneg.mpr htu
  have hp := add_pos_of_pos_of_nonneg hη hd
  have h₁ := div_nonneg hη.le hp.le
  have h₂ := div_nonneg hd hp.le
  have hs : P.η / (P.η + (u - t)) + (u - t) / (P.η + (u - t)) = 1 := by
    rw [← add_div, div_self hp.ne']
  apply (P.greatest ht).2
  constructor
  · have he := P.convex (x := (P.h u, u)) (y := (k, t - P.η)) (P.greatest hu).1.1
      (P.monotone (show P.a - P.η ≤ t - P.η by linarith [ht.1]) P.barrier) h₁ h₂ hs
    change _ ∈ P.A (P.η / (P.η + (u - t)) * u +
      (u - t) / (P.η + (u - t)) * (t - P.η)) at he
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      show (P.η * u + (u - t) * (t - P.η)) / (P.η + (u - t)) = t from
        (div_eq_iff hp.ne').mpr (by ring)] at he
    exact he
  · intro x
    have h := add_le_add (mul_le_mul_of_nonneg_left (P.upper hu x) h₁)
      (mul_le_mul_of_nonneg_left (P.below x) h₂)
    rwa [← add_mul, hs, one_mul] at h

theorem time_bound {t u} (ht : t ∈ Icc P.a P.b) (hu : u ∈ Icc P.a P.b) (htu : t ≤ u)
    (x : X) : P.h u x - P.h t x ≤ (‖v - k‖ / P.η) * (u - t) := by
  have hη := P.pos
  have hd := sub_nonneg.mpr htu
  have hm : P.η / (P.η + (u - t)) * P.h u x + (u - t) / (P.η + (u - t)) * k x
      ≤ P.h t x := P.mixing ht hu htu x
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_iff₀ (add_pos_of_pos_of_nonneg hη hd)] at hm
  have hb : v x - k x ≤ ‖v - k‖ := by
    have h := (v - k).norm_coe_le_norm x
    change ‖v x - k x‖ ≤ ‖v - k‖ at h
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hle : P.h t x - k x ≤ ‖v - k‖ := by
    linarith [show P.h t x ≤ v x from P.upper ht x]
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  linarith [mul_le_mul_of_nonneg_right hle hd]

def speed : ℝ≥0 := ⟨‖v - k‖ / P.η, div_nonneg (norm_nonneg _) P.pos.le⟩

theorem lipschitz : LipschitzOnWith P.speed P.h (Icc P.a P.b) := by
  have hdist (t) (ht : t ∈ Icc P.a P.b) (u) (hu : u ∈ Icc P.a P.b) (htu : t ≤ u) :
      dist (P.h u) (P.h t) ≤ (P.speed : ℝ) * dist u t := by
    refine (ContinuousMap.dist_le (by positivity)).mpr fun x => ?_
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show P.h t x ≤ P.h u x from P.path_mono ht hu htu x)),
      abs_of_nonneg (sub_nonneg.mpr htu)]
    exact P.time_bound ht hu htu _
  refine LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_
  rcases le_total u t with h | h
  · exact hdist u hu t ht h
  · rw [dist_comm, dist_comm t]
    exact hdist t ht u hu h

end RelaxedPath
end KneserPoulsen
