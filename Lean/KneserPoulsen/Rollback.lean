module

public import KneserPoulsen.ShiftGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lemma 2.4 (2). A uniform backward shift

Move first to the point with matrix T - U + δ d I. It belongs to
the cone by positivity of δ d I - U. The rest of the argument is
one-dimensional and only uses estimates at points in the cone.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

theorem derivative_rescale (n : ℕ) (s : Multiset ℝ) (hd : 0 < d) (t : ℝ) :
    d * (eigenvalueShift n s d).derivative.eval t =
      d ^ s.card * (eigenvalueShift n (s.map (fun x => d⁻¹ * x)) 1).derivative.eval (t / d) := by
  let u := (s.map (fun x => d⁻¹ * x)).map (fun y => t / d + y)
  have he : u.map (fun x => d * x) = s.map (fun x => t + x) := by
    simp [u, Multiset.map_map, mul_add, mul_div_cancel₀ _ hd.ne', mul_inv_cancel_left₀ hd.ne']
  have hc : u.card = s.card := by simp [u]
  rw [derivative_shift_eval, derivative_shift_eval]
  have h := identityDerivative_scale n u d
  rwa [he, hc] at h

theorem OnBranch.normalize (h : OnBranch n s d) (hd : 0 < d) :
    OnBranch n (s.map (fun x => d⁻¹ * x)) 1 := by
  have ht := h.scale (inv_pos.mpr hd).le
  rwa [inv_mul_cancel₀ hd.ne'] at ht

theorem uniform_derivative_positive (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Multiset ℝ, 0 < s.card → ∀ d : ℝ, OnBranch n s d → 0 < d →
      ∀ t : ℝ, |t| ≤ δ * d → 0 < (eigenvalueShift n s d).derivative.eval t := by
  obtain ⟨C, hC, hb⟩ := derivative_growth_one n 1
  refine ⟨min 1 (2 * C)⁻¹, by positivity, ?_⟩
  intro s hm d h hd t ht
  have h' := h.normalize hd
  have hl : |t / d| ≤ min 1 (2 * C)⁻¹ := by
    rw [abs_div, abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr ht
  have hpos := Shift.strict_near_zero (Shift.derivative_nonneg h'.coeff_nonneg) hC
    (h'.identity_pos (by simpa) one_pos) (hb _ h') (le_min_iff.mp hl).1 (le_min_iff.mp hl).2
  apply pos_of_mul_pos_right _ hd.le
  rw [derivative_rescale n s hd t]
  exact mul_pos (pow_pos hd _) hpos

theorem uniform_backward_shift {n : ℕ} (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : symmetricMatrices n × ℝ, u ∈ Γ n n → 0 < u.2 →
      0 ≤ matrixForm n (u + -(δ * u.2) • identityDirection n) →
        u + -(δ * u.2) • identityDirection n ∈ Γ n n := by
  obtain ⟨δ, hδ, hpos⟩ := uniform_derivative_positive n
  refine ⟨δ, hδ, ?_⟩
  intro u hu hd hp
  have hT : u.1.val.IsSymm := u.1.property
  have hs := (onBranch_iff le_rfl u).mpr hu
  have hm : 0 < u.1.val.charpoly.roots.card := by rwa [charpoly_roots_card hT]
  let p := eigenvalueShift n u.1.val.charpoly.roots u.2
  have hinc : StrictMonoOn (fun t => p.eval t) (Icc (-(δ * u.2)) 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuous.continuousOn
    intro t ht
    have ht' := interior_subset ht
    rw [(p.hasDerivAt t).deriv]
    exact hpos _ hm _ hs hd t (abs_le.mpr ⟨ht'.1, ht'.2.trans (mul_pos hδ hd).le⟩)
  rw [matrixForm_shift, matrixPolynomial_shift hT] at hp
  intro t ht
  rw [add_assoc, ← add_smul, matrixForm_shift, matrixPolynomial_shift hT]
  rcases lt_or_ge 0 (-(δ * u.2) + t) with ht' | ht'
  · exact hs.2 _ ht'
  · have ha : -(δ * u.2) < -(δ * u.2) + t := lt_add_of_pos_right _ ht
    exact hp.trans_lt (hinc ⟨le_rfl, ha.le.trans ht'⟩ ⟨ha.le, ht'⟩ ha)

/-- The conclusion only needs the upper bound on U. -/
theorem lemma_2_4_part_two (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : symmetricMatrices n × ℝ, u ∈ Γ n n → 0 < u.2 →
      ∀ U : symmetricMatrices n, ((δ * u.2) • (1 : Matrix (Fin n) (Fin n) ℝ) - U.val).PosSemidef →
      0 ≤ matrixPolynomial n (u.1.val - U.val) u.2 → (u.1 - U, u.2) ∈ Γ n n := by
  obtain ⟨δ, hδ, hr⟩ := uniform_backward_shift (n := n) (by omega)
  refine ⟨δ, hδ, ?_⟩
  intro u hu hd U hU hp
  let W := (δ * u.2) • (identityDirection n).1 - U
  have hw := posSemidef_mem_Γ n W hU
  let v := u + (W, (0 : ℝ))
  have hv : v ∈ Γ n n := (matrixForm_direction le_rfl).add hu hw
  have hd' : v.2 = u.2 := add_zero _
  have he : v + -(δ * v.2) • identityDirection n = (u.1 - U, u.2) := by
    rw [hd']
    apply Prod.ext
    · change u.1 + ((δ * u.2) • (identityDirection n).1 - U) +
        (-(δ * u.2)) • (identityDirection n).1 = u.1 - U
      have hneg : (-(δ * u.2)) • (identityDirection n).1 =
          -((δ * u.2) • (identityDirection n).1) := neg_smul (δ * u.2) (identityDirection n).1
      rw [hneg]
      abel
    · change v.2 + _ • (0 : ℝ) = _
      rw [smul_zero, add_zero, hd']
  have h := hr v hv (hd'.symm ▸ hd)
  rw [he] at h
  exact h hp

end KneserPoulsen
