module

public import KneserPoulsen.LargestRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Evenness and the scalar section of the cone

At fixed matrix, reducing the absolute scalar keeps points in the
same branch. When the starting point is interior, the whole scalar
interval is interior. The polynomial cannot decrease on reduction.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

open Garding Matrix

variable {n m : ℕ} {d t L α ρ : ℝ}

variable {T : symmetricMatrices m} {u v : symmetricMatrices m × ℝ}

theorem add_mem_interior_Γ (hm : m ≤ n) (hu : u ∈ Γ n m) (hv : v ∈ interior (Γ n m)) :
    u + v ∈ interior (Γ n m) := by
  have h := matrixForm_direction hm
  rw [Γ, h.interior_cone] at hv ⊢
  rw [Γ, h.same_cone hv] at hu
  rw [h.same_strict hv]
  simpa only [one_smul] using shift_strict hu one_pos

theorem scale_interior_Γ (hm : m ≤ n) (hu : u ∈ interior (Γ n m)) (ht : 0 < t) :
    t • u ∈ interior (Γ n m) := by
  have h := matrixForm_direction hm
  rw [Γ, h.interior_cone] at hu ⊢
  exact h.toForm.scale_strict hu ht

theorem scalar_neg_mem_Γ (hu : (T, d) ∈ Γ n m) : (T, -d) ∈ Γ n m := by
  simpa only [mem_Γ, matrixPolynomial_even] using hu

theorem scalar_neg_interior (hm : m ≤ n) (hu : (T, d) ∈ interior (Γ n m)) :
    (T, -d) ∈ interior (Γ n m) := by
  simpa only [mem_interior_Γ hm, matrixPolynomial_even] using hu

theorem scalar_combination (T : symmetricMatrices m) (hd : 0 < d) (ht : |t| ≤ d) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • (T, d) + b • (T, -d) = (T, t) := by
  let a := (d + t) / (2 * d)
  let b := (d - t) / (2 * d)
  have hab : a + b = 1 := by
    unfold a b
    field_simp
    ring
  have hb := abs_le.mp ht
  refine ⟨a, b, div_nonneg (by linarith) (by positivity),
    div_nonneg (by linarith) (by positivity), hab, Prod.ext ?_ ?_⟩
  · change a • T + b • T = T
    rw [← add_smul, hab, one_smul]
  · change a * d + b * (-d) = t
    unfold a b
    field_simp
    ring

theorem reduce_scalar (hm : m ≤ n) (hu : (T, d) ∈ Γ n m) (hd : 0 < d) (ht : |t| ≤ d) :
    (T, t) ∈ Γ n m := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := scalar_combination T hd ht
  rw [← he]
  exact (matrixForm_direction hm).convex hu (scalar_neg_mem_Γ hu) ha hb hab

theorem reduce_scalar_interior (hm : m ≤ n) (hu : (T, d) ∈ interior (Γ n m))
    (hd : 0 < d) (ht : |t| ≤ d) : (T, t) ∈ interior (Γ n m) := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := scalar_combination T hd ht
  rw [← he]
  exact (matrixForm_direction hm).convex.interior hu (scalar_neg_interior hm hu) ha hb hab

theorem reduce_scalar_le (hm : m ≤ n) (hm' : 0 < m) (hu : (T, d) ∈ Γ n m)
    (hd : 0 < d) (ht : |t| ≤ d) :
    matrixPolynomial n T.val d ≤ matrixPolynomial n T.val t := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := scalar_combination T hd ht
  have h := matrixForm_direction hm
  have hc := (h.concave hm').2 hu (scalar_neg_mem_Γ hu) ha hb hab
  rw [he] at hc
  simp only [matrixForm, matrixPolynomial_even, smul_eq_mul, ← add_mul, hab, one_mul] at hc
  exact (Real.rpow_le_rpow_iff (h.nonneg hu) (h.nonneg (reduce_scalar hm hu hd ht))
    (inv_pos.mpr (by exact_mod_cast hm'))).mp hc

theorem scalarPair_bound
    (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)
    (hL : 0 < L) (hρ : |ρ| ≤ L) : scalarPair n (α * L) ρ ∈ Γ n n := by
  have h := (matrixForm_direction (le_refl n)).scale (scalarPair_mem hα le_rfl) hL.le
  rw [scalarPair_smul, mul_one, mul_comm L] at h
  exact reduce_scalar le_rfl h hL hρ

theorem shift_interior {u : symmetricMatrices n × ℝ} (hn : 2 ≤ n)
    (hu : u ∈ Γ n n) (hd : 0 < u.2) (hL : 0 < L) (ht : 0 < t)
    (hρ : |ρ| ≤ u.2 + t * L) :
    (u.1 + (t * L) • (identityDirection n).1, ρ) ∈ interior (Γ n n) := by
  have hv := scale_interior_Γ le_rfl (unitPair_interior hn) (mul_pos ht hL)
  rw [scalarPair_smul, mul_one] at hv
  exact reduce_scalar_interior le_rfl (add_mem_interior_Γ le_rfl hu hv)
    (add_pos hd (mul_pos ht hL)) hρ

end KneserPoulsen
