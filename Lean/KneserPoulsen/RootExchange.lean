module

public import KneserPoulsen.RootCrossing
import Mathlib.Tactic.Ring

/-!
# Exchanging the two variables of a real-rooted pencil

Apply the Nuij perturbation only in the first direction, on a fixed
compact interval of the second parameter. Interpolation preserves
polynomiality and the leading coefficient in the second direction.
This avoids any global simplicity assumption on parallel lines.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.RealRoots

variable {m : ℕ} {a b c : ℝ} {P Q : ℝ → ℝ[X]}

def exchange (m : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) (Q : ℝ → ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (m + 1), L (basis m i) • Q (i : ℝ)

theorem exchange_eval (L : ℝ[X] →ₗ[ℝ] ℝ) (hd : ∀ s, (P s).natDegree = m)
    (h : ∀ s t, (P s).eval t = c * (Q t).eval s) (s : ℝ) :
    L (P s) = c * (exchange m L Q).eval s := by
  rw [observe L (hd s).le, exchange, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, eval_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem exchange_monic (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : L 1 = 1)
    (hq : ∀ t, (Q t).Monic) (hd : ∀ t, (Q t).natDegree = m) :
    (exchange m L Q).Monic ∧ (exchange m L Q).natDegree = m := by
  have hd' : (exchange m L Q).natDegree ≤ m :=
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans (hd _).le
  have hc (t : ℝ) : (Q t).coeff m = 1 := by
    rw [← hd t, coeff_natDegree, (hq t).leadingCoeff]
  have he : (exchange m L Q).coeff m = 1 := by
    rw [exchange, finsetSum_coeff, ← hL, observe L (show (1 : ℝ[X]).natDegree ≤ m by simp)]
    simp [hc]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one m hd' he,
    natDegree_eq_of_le_of_coeff_ne_zero hd' (he.trans_ne one_ne_zero)⟩

theorem perturb_evaluation (hd : ∀ s, (P s).natDegree = m)
    (h : ∀ s t, (P s).eval t = c * (Q t).eval s) (t : ℝ) :
    Continuous fun z : ℝ × ℝ => (Nuij.perturb m z.1 (P z.2)).eval t := by
  have he (z : ℝ × ℝ) : (Nuij.perturb m z.1 (P z.2)).eval t =
      ∑ i ∈ Finset.range (m + 1), (c * (Q (i : ℝ)).eval z.2) *
        (Nuij.perturb m z.1 (basis m i)).eval t := by
    rw [observe (Nuij.perturb m z.1) (hd _).le, eval_finsetSum]
    simp_rw [eval_smul, h, smul_eq_mul]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul
    ((Q (i : ℝ)).continuous.comp continuous_snd)).mul
    ((Nuij.perturb_continuous m (basis m i) t).comp continuous_fst)

theorem exchange_splits (hc : c ≠ 0) (hab : a ≤ b)
    (hp : ∀ s, (P s).Monic) (hd : ∀ s, (P s).natDegree = m)
    (hs : ∀ s, (P s).Splits) (hq : ∀ t, (Q t).Monic) (he : ∀ t, (Q t).natDegree = m)
    (h : ∀ s t, (P s).eval t = c * (Q t).eval s)
    (ha : ∀ t, (P a).IsRoot t → 0 < t) (hb : ∀ t, (P b).IsRoot t → t < 0) :
    (Q 0).Splits := by
  have hspec (z : ℝ × ℝ) := Nuij.perturb_spec (hp z.2) (hs z.2) m z.1
  obtain ⟨u, hu, hur⟩ := continuous_roots (m := m)
    (P := fun z : ℝ × ℝ => Nuij.perturb m z.1 (P z.2))
    (fun z => (hspec z).1) (fun z => (hspec z).2.1.trans (hd _))
    (fun z => (hspec z).2.2) (perturb_evaluation hd h)
  have hr (s : ℝ) (i : Fin m) : (P s).IsRoot (u (0, s) i) := by
    have hs' : P s = product (u (0, s)) := by simpa only [Nuij.perturb_zero] using hur (0, s)
    rw [hs']
    exact product_isRoot _ _
  have ht (s : ℝ) (i : Fin m) :
      Tendsto (fun δ : ℝ => u (δ, s) i) (𝓝[>] 0) (𝓝 (u (0, s) i)) :=
    (((continuous_apply i).comp (hu.comp
      (continuous_id.prodMk (continuous_const (y := s))))).tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, 0 < u (δ, a) i :=
    eventually_all.mpr fun i => (ht a i).eventually (lt_mem_nhds (ha _ (hr a i)))
  have hneg : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, u (δ, b) i < 0 :=
    eventually_all.mpr fun i => (ht b i).eventually (gt_mem_nhds (hb _ (hr b i)))
  let q := fun δ => exchange m (Nuij.value m δ) Q
  have hq' (δ s : ℝ) : (Nuij.perturb m δ (P s)).eval 0 = c * (q δ).eval s := by
    rw [← Nuij.value_eq]
    exact exchange_eval _ hd h s
  refine splits_limit (l := 𝓝[>] (0 : ℝ)) (q := q) (he 0).le ?_ ?_
  · intro s
    have hlim := ((Nuij.perturb_continuous m (P s) 0).tendsto 0).div_const c
    simp_rw [hq', mul_div_cancel_left₀ _ hc] at hlim
    have hzero := hq' 0 s
    rw [Nuij.perturb_zero, h] at hzero
    rw [mul_left_cancel₀ hc hzero]
    exact hlim.mono_left nhdsWithin_le_nhds
  · filter_upwards [hpos, hneg, self_mem_nhdsWithin] with δ hδa hδb hδ
    have hn := (show 0 < δ from hδ).ne'
    obtain ⟨hm, hd'⟩ := exchange_monic _ (Nuij.value_one m δ) hq he
    refine ⟨hm, hd', crossing (u := fun s => u (δ, s)) hab hm hd'
      (hu.comp (continuous_const.prodMk continuous_id)) ?_ hδa hδb ?_⟩
    · intro s
      apply tuple_injective
      rw [← hur (δ, s)]
      exact Nuij.simple (hp s) (hd s).le (hs s) hn
    · intro s i hi
      apply (mul_eq_zero.mp (show c * (q δ).eval s = 0 from ?_)).resolve_left hc
      rw [← hq', hur (δ, s)]
      exact product_isRoot_iff.mpr ⟨i, hi.symm⟩

end KneserPoulsen.RealRoots
