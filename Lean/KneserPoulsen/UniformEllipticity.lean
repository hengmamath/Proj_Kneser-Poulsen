module

public import KneserPoulsen.CompactEllipticity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An ellipticity constant uniform in all eigenvalues, Lemma 2.3 (2)

Induct on the allowed size while keeping n fixed. If any eigenvalue
is large, remove it and use the induction bound on the remaining
coordinates. The coefficient error is independent of the removed
coordinate, so half the induction constant absorbs it.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen

variable {m n : ℕ} {d x y t : ℝ} {s : Multiset ℝ}

private theorem large_coordinate {a c C : ℝ} (h : OnBranch n (x ::ₘ s) 1)
    (hc : 0 < c) (ha : a ≤ 1) (hac : a ≤ c / 2)
    (hx : 2 * C / c < x)
    (hsmall : c * lowerSum s 1 ≤ identityDerivative n s 1)
    (herr : x * identityDerivative n s 1 + Polar.form (fun _ => 1) s ≤
      identityDerivative n (x ::ₘ s) 1 + C * lowerSum s 1) :
    a * lowerSum (x ::ₘ s) 1 ≤ identityDerivative n (x ::ₘ s) 1 := by
  have hn : 0 ≤ x := h.eigen_nonneg (Multiset.mem_cons_self _ _)
  have hs (y) (hy : y ∈ s) := h.delete.eigen_nonneg hy
  have hb : a * x + C ≤ x * c := by
    linarith [(div_lt_iff₀ hc).mp hx, mul_le_mul_of_nonneg_right hac hn]
  apply le_of_add_le_add_right (a := C * lowerSum s 1)
  calc
    _ = (a * x + C) * lowerSum s 1 + a * Polar.form (fun _ => 1) s := by
      rw [lowerSum_cons]
      ring
    _ ≤ x * c * lowerSum s 1 + Polar.form (fun _ => 1) s :=
      add_le_add (mul_le_mul_of_nonneg_right hb (lowerSum_nonneg hs))
        (mul_le_of_le_one_left (Polar.form_nonneg _ hs (fun _ _ => zero_le_one)) ha)
    _ ≤ x * identityDerivative n s 1 + Polar.form (fun _ => 1) s := by
      rw [mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hsmall hn) _
    _ ≤ _ := herr

theorem uniform_ellipticity_one (hm : m ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Multiset ℝ, s.card ≤ m → OnBranch n s 1 →
      c * lowerSum s 1 ≤ identityDerivative n s 1 := by
  induction m with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro s hs _
    have he : s = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [he, lowerSum, lowerWeight, identityDerivative_eq, Polar.derivativeWeight]
  | succ m ih =>
    obtain ⟨c, hc, hsmall⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨C, _, herr⟩ := identityDerivative_cons_bound n
    obtain ⟨b, hb, hbounded⟩ := bounded_ellipticity (Nat.succ_pos _) hm (2 * C / c)
    let a := min 1 (min (c / 2) b)
    have hac : a ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hab : a ≤ b := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨a, lt_min one_pos (lt_min (half_pos hc) hb), ?_⟩
    intro s hs h
    have hA := lowerSum_nonneg (s := s) (fun _ hx => h.eigen_nonneg hx)
    rcases Nat.le_succ_iff.mp hs with hs | hs
    · exact (mul_le_mul_of_nonneg_right (hac.trans (half_le_self hc.le)) hA).trans
        (hsmall s hs h)
    by_cases hK : ∀ x ∈ s, x ≤ 2 * C / c
    · exact (mul_le_mul_of_nonneg_right hab hA).trans (hbounded s hs h hK)
    push Not at hK
    obtain ⟨x, hx, hx'⟩ := hK
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.card_cons] at hs
    exact large_coordinate h hc (min_le_left _ _) hac hx' (hsmall t (by omega) h.delete)
      (herr t h.delete.1 (fun _ hy => h.delete.eigen_nonneg hy) x)

theorem uniform_ellipticity (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Multiset ℝ, ∀ d : ℝ, OnBranch n s d → 0 < d →
      c * lowerSum s d ≤ identityDerivative n s d := by
  obtain ⟨c, hc, hbound⟩ := uniform_ellipticity_one (le_refl n)
  refine ⟨c, hc, ?_⟩
  intro s d h hd
  let u := s.map (fun x => d⁻¹ * x)
  have hu : OnBranch n u 1 := by
    have ht := h.scale (inv_pos.mpr hd).le
    rwa [inv_mul_cancel₀ hd.ne'] at ht
  have he : u.map (fun x => d * x) = s := by
    simp [u, Multiset.map_map, mul_inv_cancel_left₀ hd.ne']
  have hl := lowerSum_scale u d
  have hr := identityDerivative_scale n u d
  rw [he] at hl hr
  apply le_of_mul_le_mul_left _ hd
  rw [mul_left_comm d, hl, hr, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hbound _ hu.1 hu) (pow_nonneg hd.le _)

theorem matrix_identityDerivative (n : ℕ) (T : Matrix (Fin m) (Fin m) ℝ)
    (hT : T.IsSymm) (d : ℝ) :
    HasDerivAt (fun t : ℝ => matrixPolynomial n (T + t • 1) d)
      (identityDerivative n T.charpoly.roots d) 0 := by
  simp_rw [matrixPolynomial_shift hT]
  exact Polynomial.hasDerivAt _ _

theorem lemma_2_3_part_two (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → m ≤ n →
      ∀ u : symmetricMatrices m × ℝ, u ∈ Γ n m → 0 < u.2 →
        c * (∑ j ∈ Finset.range m, u.2 ^ (m - 1 - j) * u.1.val.charpoly.roots.esymm j) ≤
          deriv (fun t : ℝ => matrixPolynomial n (u.1.val + t • 1) u.2) 0 := by
  obtain ⟨c, hc, he⟩ := uniform_ellipticity n
  refine ⟨c, hc, ?_⟩
  intro m _ hmn u hu hd
  have hT : u.1.val.IsSymm := u.1.property
  have h := he _ _ ((onBranch_iff hmn u).mpr hu) hd
  rw [lowerSum_eq, charpoly_roots_card hT] at h
  rwa [(matrix_identityDerivative _ _ hT _).deriv]

end KneserPoulsen
