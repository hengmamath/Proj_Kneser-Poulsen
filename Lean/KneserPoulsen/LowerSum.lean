module

public import KneserPoulsen.DerivativeWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The comparison sum in Lemma 2.3 (2)

For nonnegative eigenvalues, a form with vanishing leading weight
is bounded by a constant times this sum at scalar one. Only finitely
many weights occur when the size is at most the ambient dimension.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

def lowerWeight (d : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => d ^ j

def lowerSum (s : Multiset ℝ) (d : ℝ) : ℝ := Polar.form (lowerWeight d) s

theorem lowerSum_eq (s : Multiset ℝ) (d : ℝ) :
    lowerSum s d = ∑ j ∈ Finset.range s.card, d ^ (s.card - 1 - j) * s.esymm j := by
  rw [lowerSum, Polar.form_eq_sum, Finset.sum_range_succ', lowerWeight, mul_zero,
    add_zero, ← Finset.sum_range_reflect (fun j => d ^ (s.card - 1 - j) * s.esymm j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [lowerWeight, show s.card - 1 - (s.card - 1 - j) = j by omega,
    show s.card - (j + 1) = s.card - 1 - j by omega, mul_comm]

theorem lowerSum_scale (s : Multiset ℝ) (d : ℝ) :
    d * lowerSum (s.map (fun x => d * x)) d = d ^ s.card * lowerSum s 1 := by
  apply Polar.form_scale
  intro j
  cases j with
  | zero => simp [lowerWeight]
  | succ j => simp [lowerWeight, pow_succ, mul_comm]

theorem lowerSum_nonneg (hs : ∀ x ∈ s, 0 ≤ x) : 0 ≤ lowerSum s 1 := by
  rw [lowerSum_eq]
  simp only [one_pow, one_mul]
  exact Finset.sum_nonneg fun i _ => Polar.esymm_nonneg hs i

theorem lowerSum_pos (hs : ∀ x ∈ s, 0 ≤ x) (hm : 0 < s.card) : 0 < lowerSum s 1 := by
  rw [lowerSum_eq]
  simp only [one_pow, one_mul]
  exact Finset.sum_pos' (fun i _ => Polar.esymm_nonneg hs i)
    ⟨0, Finset.mem_range.mpr hm, by simp⟩

theorem lowerSum_cons (s : Multiset ℝ) (x : ℝ) :
    lowerSum (x ::ₘ s) 1 = x * lowerSum s 1 + Polar.form (fun _ => 1) s := by
  have he : Polar.shift (lowerWeight 1) = fun _ => 1 := by
    funext j
    simp [Polar.shift, lowerWeight]
  rw [lowerSum, Polar.form_affine, he, lowerSum]

namespace Polar

theorem form_nonneg (a : ℕ → ℝ) (hs : ∀ x ∈ s, 0 ≤ x)
    (ha : ∀ j ≤ s.card, 0 ≤ a j) : 0 ≤ form a s := by
  rw [form_eq_sum]
  exact Finset.sum_nonneg fun j hj => mul_nonneg (esymm_nonneg hs _)
    (ha j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem form_bound (a : ℕ → ℝ) (ha : a 0 = 1) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Multiset ℝ, s.card ≤ n → (∀ x ∈ s, 0 ≤ x) →
      form (fun _ => 1) s ≤ form a s + C * lowerSum s 1 := by
  obtain ⟨b, hb⟩ := ((Finset.range (n + 1)).image (fun j => 1 - a j)).bddAbove
  refine ⟨max b 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro s hm hs
  rw [lowerSum, form_eq_sum, form_eq_sum, form_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_left_comm (max b 1), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (esymm_nonneg hs _)
  cases j with
  | zero => simp [ha, lowerWeight]
  | succ j =>
    have hbound : 1 - a (j + 1) ≤ b := hb (Finset.mem_image.mpr ⟨j + 1,
      Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ hm)), rfl⟩)
    rw [lowerWeight, one_pow, mul_one]
    linarith [le_max_left b (1 : ℝ)]

end Polar

theorem identityDerivative_cons_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Multiset ℝ, s.card ≤ n → (∀ x ∈ s, 0 ≤ x) → ∀ x : ℝ,
      x * identityDerivative n s 1 + Polar.form (fun _ => 1) s ≤
        identityDerivative n (x ::ₘ s) 1 + C * lowerSum s 1 := by
  let a := Polar.derivativeWeight (legendreWeight n 1)
  have ha : Polar.shift a 0 = 1 := by simp [a, Polar.shift, Polar.derivativeWeight]
  obtain ⟨C, hC, hb⟩ := Polar.form_bound _ ha n
  refine ⟨C, hC, fun s hm hs x => ?_⟩
  rw [identityDerivative_eq, identityDerivative_eq, Polar.form_affine, add_assoc]
  exact add_le_add_right (hb s hm hs) _

end KneserPoulsen
