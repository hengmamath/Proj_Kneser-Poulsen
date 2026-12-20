module

public import KneserPoulsen.LowerSum

/-!
# A positive lower bound on bounded eigenvalue sets

The full closed cone is used in the compactness argument, so a minimizer
is allowed to have zero polynomial value.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

theorem continuous_identityDerivative (n m : ℕ) (d : ℝ) :
    Continuous (fun r : Fin m → ℝ => identityDerivative n (List.ofFn r) d) := by
  simp_rw [identityDerivative_eq]
  exact Polar.continuous_form _ _

theorem continuous_lowerSum (m : ℕ) (d : ℝ) :
    Continuous (fun r : Fin m → ℝ => lowerSum (List.ofFn r) d) :=
  Polar.continuous_form _ _

theorem bounded_ellipticity (hm : 0 < m) (hmn : m ≤ n) (K : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Multiset ℝ, s.card = m → OnBranch n s 1 →
      (∀ x ∈ s, x ≤ K) → c * lowerSum s 1 ≤ identityDerivative n s 1 := by
  let S := Icc (0 : Fin m → ℝ) (fun _ => K) ∩
    (fun r => diagonalPair r 1) ⁻¹' Γ n m
  let f := fun r : Fin m → ℝ => identityDerivative n (List.ofFn r) 1
  let g := fun r : Fin m → ℝ => lowerSum (List.ofFn r) 1
  have hc : IsCompact S := isCompact_Icc.inter_right
    ((matrixForm_direction hmn).isClosed_cone.preimage (diagonalPair_continuous _ _))
  have hp (r : Fin m → ℝ) (hr : r ∈ S) : 0 < f r ∧ 0 < g r := by
    have hu := (diagonal_mem hmn r 1).mp hr.2
    have hd : 0 < (↑(List.ofFn r) : Multiset ℝ).card := by simpa using hm
    exact ⟨hu.identity_pos hd one_pos, lowerSum_pos (fun _ hx => hu.eigen_nonneg hx) hd⟩
  have hb : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ S, c * g r ≤ f r := by
    by_cases hn : S.Nonempty
    · have hdiv : ContinuousOn (f / g) S := (continuous_identityDerivative n m 1).continuousOn.div
        (continuous_lowerSum m 1).continuousOn fun r hr => (hp r hr).2.ne'
      obtain ⟨r, hr, hmin⟩ := hc.exists_isMinOn hn hdiv
      exact ⟨f r / g r, div_pos (hp r hr).1 (hp r hr).2, fun q hq =>
        (le_div_iff₀ (hp q hq).2).mp (hmin hq)⟩
    · exact ⟨1, one_pos, fun r hr => (hn ⟨r, hr⟩).elim⟩
  obtain ⟨c, hc', hb'⟩ := hb
  refine ⟨c, hc', ?_⟩
  intro s hs hu hK
  obtain ⟨r, hr⟩ : ∃ r : Fin m → ℝ, (↑(List.ofFn r) : Multiset ℝ) = s := by
    subst m
    exact ofFn_exists s
  have hmem (i : Fin m) : r i ∈ s := by
    rw [← hr, Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hS : r ∈ S := ⟨⟨fun i => hu.eigen_nonneg (hmem i), fun i => hK _ (hmem i)⟩,
    (diagonal_mem hmn r 1).mpr (by rwa [hr])⟩
  simpa only [f, g, hr] using hb' r hS

end KneserPoulsen
