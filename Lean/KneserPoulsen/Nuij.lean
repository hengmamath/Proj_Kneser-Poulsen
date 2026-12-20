module

public import KneserPoulsen.NuijStep
public import KneserPoulsen.RootContinuity

/-!
# Separating all roots, including repeated cofactors

After as many perturbations as the degree, every multiplicity is at
most one. The perturbation is linear in the input polynomial and
continuous in the real perturbation parameter.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology

namespace KneserPoulsen.Nuij

variable {p : ℝ[X]} {δ : ℝ} {m : ℕ}

def perturb (k : ℕ) (δ : ℝ) : Module.End ℝ ℝ[X] := (step δ) ^ k

theorem perturb_succ (k : ℕ) (δ : ℝ) (p : ℝ[X]) :
    perturb (k + 1) δ p = step δ (perturb k δ p) := by
  rw [perturb, pow_succ', mul_apply_eq_comp]
  rfl

theorem perturb_zero (k : ℕ) (p : ℝ[X]) : perturb k 0 p = p := by
  induction k with
  | zero => simp [perturb]
  | succ k ih => simp [perturb_succ, step_apply, ih]

theorem perturb_one (k : ℕ) (δ : ℝ) : perturb k δ 1 = 1 := by
  induction k with
  | zero => simp [perturb]
  | succ k ih => simp [perturb_succ, step_apply, ih]

theorem perturb_continuous (k : ℕ) (p : ℝ[X]) (t : ℝ) :
    Continuous (fun δ => (perturb k δ p).eval t) := by
  induction k generalizing p with
  | zero =>
    simp [perturb]
    exact continuous_const
  | succ k ih =>
    have h (δ : ℝ) : perturb (k + 1) δ p =
        perturb k δ p + δ • perturb k δ p.derivative := by
      rw [perturb, pow_succ, mul_apply_eq_comp]
      change perturb k δ (p + δ • p.derivative) = _
      rw [map_add, map_smul]
    simp_rw [h, eval_add, eval_smul]
    exact (ih p).add (continuous_id.smul (ih p.derivative))

theorem perturb_spec (hp : p.Monic) (hs : p.Splits) (k : ℕ) (δ : ℝ) :
    (perturb k δ p).Monic ∧ (perturb k δ p).natDegree = p.natDegree ∧
      (perturb k δ p).Splits := by
  induction k with
  | zero => simpa only [perturb, pow_zero, one_apply_eq_self] using
      (show p.Monic ∧ p.natDegree = p.natDegree ∧ p.Splits from ⟨hp, rfl, hs⟩)
  | succ k ih =>
    rw [perturb_succ]
    exact ⟨(step_monic ih.1 δ).1, (step_monic ih.1 δ).2.trans ih.2.1,
      step_splits ih.1 ih.2.2 δ⟩

theorem multiplicity_le (hp : p.Monic) (hs : p.Splits) (hδ : δ ≠ 0)
    (k : ℕ) (x : ℝ) :
    (perturb k δ p).rootMultiplicity x ≤ max 1 (p.rootMultiplicity x - k) := by
  induction k with
  | zero => simp [perturb]
  | succ k ih =>
    rw [perturb_succ]
    obtain ⟨hm, _, hs'⟩ := perturb_spec hp hs k δ
    by_cases h : 1 < (step δ (perturb k δ p)).rootMultiplicity x
    · rw [old_multiplicity hm (multiple_old hm hs' h) hδ]
      omega
    · omega

theorem simple (hp : p.Monic) (hd : p.natDegree ≤ m) (hs : p.Splits)
    (hδ : δ ≠ 0) : (perturb m δ p).roots.Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro x
  have h := (Multiset.count_le_card x p.roots).trans (p.card_roots'.trans hd)
  rw [count_roots] at h ⊢
  exact (multiplicity_le hp hs hδ m x).trans (by omega)

/-- Evaluation at zero after separating roots. -/
def value (k : ℕ) (δ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ := (lcoeff ℝ 0).comp (perturb k δ)

theorem value_eq (k : ℕ) (δ : ℝ) (p : ℝ[X]) : value k δ p = (perturb k δ p).eval 0 := by
  rw [value, LinearMap.comp_apply, lcoeff_apply, coeff_zero_eq_eval_zero]

theorem value_one (k : ℕ) (δ : ℝ) : value k δ 1 = 1 := by
  rw [value_eq, perturb_one, eval_one]

end KneserPoulsen.Nuij
