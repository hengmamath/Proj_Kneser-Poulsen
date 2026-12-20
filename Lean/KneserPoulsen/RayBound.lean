module

public import KneserPoulsen.JetRay

/-!
# Uniform decay on compact families of local data

The compact set can include arbitrarily chosen frame representatives.
A lower bound keeping the first-order direction away from zero is
encoded by exclusion of zero on this compact set.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

open MeasureTheory

abbrev Data (n : ℕ) :=
  Matrix (Fin n) (Fin n) ℝ × ℝ × HeightJet n × HeightJet n

def integrand (q : Data n) (t : ℝ) : ℝ :=
  jetDensity q.1 q.2.1 (q.2.2.1 + t • q.2.2.2)

def normalized (q : Data n) (t : ℝ) : ℝ :=
  scaledDensity q.1 q.2.1 (1-t) ((1-t) • q.2.2.1 + t • q.2.2.2)

theorem normalized_eq (q : Data n) (ht : 0 < t) :
    normalized q (fraction t) = (1+t)^(n+1) * integrand q t := by
  have he : 1 - fraction t = (1+t)⁻¹ := by unfold fraction; field_simp; ring
  have hf : (1+t)⁻¹ • q.2.2.1 + fraction t • q.2.2.2 =
      (1+t)⁻¹ • (q.2.2.1 + t • q.2.2.2) := by
    rw [smul_add, smul_smul, fraction, div_eq_inv_mul]
  rw [normalized, he, hf, scaledDensity_smul _ _ _ (by positivity), inv_pow,
    div_inv_eq_mul, mul_comm, integrand]

theorem continuous_integrand (q : Data n) : Continuous (integrand q) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (smooth_jetDensity (contDiffAt_const (c := q.1)) (contDiffAt_const (c := q.2.1))
    ((contDiffAt_const (c := q.2.2.1)).add (contDiffAt_id.smul
      (contDiffAt_const (c := q.2.2.2))))).continuousAt

variable {K : Set (Data n)}

theorem smooth_normalized {z : Data n × ℝ} (hv : z.1.2.2.2.1 ≠ 0)
    (ht : z.2 ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun y : Data n × ℝ => normalized y.1 y.2) z := by
  have h : ContDiffAt ℝ ∞ (@Prod.fst (Data n) ℝ) z := contDiffAt_fst
  have h' : ContDiffAt ℝ ∞ (@Prod.snd (Data n) ℝ) z := contDiffAt_snd
  have ha := (contDiffAt_const (c := (1 : ℝ))).sub h'
  exact smooth_scaledDensity h.fst h.snd.fst ha
    ((ha.smul h.snd.snd.fst).add (h'.smul h.snd.snd.snd))
    (compactJet_pos _ _ hv ht)

theorem uniform_decay (hK : IsCompact K) (hv : ∀ q ∈ K, q.2.2.2.1 ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K, ∀ t : ℝ, 0 < t → ‖integrand q t‖ ≤ M / (1+t)^(n+1) := by
  have hc : ContinuousOn (fun y : Data n × ℝ => normalized y.1 y.2) (K ×ˢ Icc (0 : ℝ) 1) :=
    fun y hy => (smooth_normalized (z := y) (hv _ hy.1) hy.2).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun q hq t ht => ?_⟩
  have ht' : fraction t ∈ Icc 0 1 := Ioo_subset_Icc_self
    (fraction_image ▸ mem_image_of_mem _ ht)
  have hm : ‖normalized q (fraction t)‖ ≤ M := hM (q, fraction t) ⟨hq, ht'⟩
  rw [normalized_eq _ ht, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity),
    mul_comm] at hm
  exact (le_div_iff₀ (by positivity)).mpr (hm.trans (le_max_left _ _))

theorem uniform_majorant (hn : 0 < n) (hK : IsCompact K) (hv : ∀ q ∈ K, q.2.2.2.1 ≠ 0) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) volume ∧
      ∀ q ∈ K, ∀ t : ℝ, 0 < t → ‖integrand q t‖ ≤ g t := by
  obtain ⟨M, hM, hm⟩ := uniform_decay hK hv
  have hi : IntegrableOn (fun t : ℝ => 1 / (1+t)^2) (Ioi 0) volume :=
    (substitute (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => mul_one _)).1
  refine ⟨_, hi.integrable.const_mul M, fun q hq t ht => (hm q hq t ht).trans ?_⟩
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_left hM (by positivity)
    (pow_le_pow_right₀ (by linarith) (by omega))

end Ray
end KneserPoulsen
