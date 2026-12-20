module

public import KneserPoulsen.SmoothShifts
public import KneserPoulsen.HeightBounds

/-!
# From the determinant estimate to the maximum test in Section 8.2

At a smooth maximum it suffices that the Hessian be nonpositive. The
gradient term in the denominator can be discarded. The result extends to
limits because maximum values converge under uniform convergence.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

variable {A B C : Matrix (Fin n) (Fin n) ℝ} {x : FirstJet n} {H K : symmetricMatrices n}
  {u v : HeightJet n}

theorem determinant_at_constant (B : Matrix (Fin n) (Fin n) ℝ) (x : FirstJet n) :
    (jetMatrix B (x, 0)).val.det = (x 0)^n * (Bᴴ * B).det := by
  rw [jetMatrix_val, Submodule.coe_zero, zero_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.det_smul, Fintype.card_fin]

theorem max_jet_estimate (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hH : (x, H) ∈ admissibleJets B γ ε) (hs : (-H.val).PosSemidef) :
    0 < x 0 ∧ ε ≤ (γ * (Bᴴ * B).det) * (x 0)^n /
      (Real.sqrt (1 + (x 0)^2)) ^ (2*n+1) := by
  have h₀ : (x, 0) ∈ admissibleJets B γ ε := by
    have he := hessians_add (H := H) (x := x) hB hγ hε hH (-H) hs
    rw [add_neg_cancel] at he
    exact he
  have hp : 0 < x 0 := by
    have he := (hessian_lower (x := x) (H := 0) (γ := γ) (ε := ε) hn hB h₀).diag_pos
      (i := ⟨0, by omega⟩)
    simpa using he
  have hd : Real.sqrt (1 + (x 0)^2) ≤ jetLength x := by
    rw [← Real.sqrt_sq (jetLength_pos x).le, jetLength_coordinates]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hb := ((admissibleJets_iff hγ).mp h₀).2.trans (jetDensity_bounds hn hγ hε h₀).2
  have hc := (posDef_jetMatrix hn h₀).det_pos
  rw [determinant_at_constant] at hb hc
  rw [mul_assoc, mul_comm (Bᴴ * B).det]
  exact ⟨hp, hb.trans (div_le_div_of_nonneg_left (mul_pos hγ hc).le
    (by positivity) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hd _))⟩

theorem tendsto_max_values {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {u : ℕ → C(Y, ℝ)} {s : C(Y, ℝ)} {p : ℕ → Y} {q : Y}
    (hu : Tendsto u atTop (𝓝 s)) (hp : ∀ i y, u i y ≤ u i (p i)) (hq : ∀ y, s y ≤ s q) :
    Tendsto (fun i => u i (p i)) atTop (𝓝 (s q)) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [Metric.tendsto_nhds.mp hu r hr] with i hi
  have h (y : Y) := (ContinuousMap.dist_apply_le_dist (f := u i) (g := s) y).trans_lt hi
  simp only [Real.dist_eq, abs_lt] at h ⊢
  constructor
  · linarith [(h q).1, hp i q]
  · linarith [(h (p i)).2, hq (p i)]

theorem maximumTest_of_closure {S C : ℕ → Set C(Sphere n, ℝ)} {ε : ℕ → ℝ} {K : ℝ}
    (hn : 2 ≤ n) (hε : ∀ k, 0 < ε k) (hK : 0 < K)
    (hclose : ∀ k, C k ⊆ closure (S k))
    (hs : ∀ k, ∀ s ∈ S k, ∀ p, (∀ q, s q ≤ s p) →
      ∃ (B : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x : FirstJet n) (H : symmetricMatrices n),
        IsUnit B ∧ 0 < γ ∧ γ * (Bᴴ * B).det = K ∧ x 0 = s p ∧
        (x,H) ∈ admissibleJets B γ (ε k) ∧ (-H.val).PosSemidef) :
    MaximumTest C ε := by
  refine ⟨K, hK, ?_⟩
  intro k s hc q hq
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hclose k hc)
  have hmax (i : ℕ) : ∃ p, ∀ y, u i y ≤ u i p := by
    obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn ⟨q, mem_univ _⟩
      (u i).continuous.continuousOn
    exact ⟨p, fun y => hp (mem_univ y)⟩
  choose p hp using hmax
  let F := fun a : ℝ => K * a ^ n / Real.sqrt (1 + a^2) ^ (2*n+1)
  have hF : Continuous F := by
    unfold F
    exact (continuous_const.mul (continuous_id.pow _)).div
      ((continuous_const.add (continuous_id.pow _)).sqrt.pow _) (fun a => by positivity)
  have h (i : ℕ) : 0 < u i (p i) ∧ ε k ≤ F (u i (p i)) := by
    obtain ⟨B, γ, x, H, hi, hγ, he, hx, ha, hh⟩ := hs k _ (hu i) _ (hp i)
    have hv := max_jet_estimate hn hi hγ (hε k).le ha hh
    rw [he, hx] at hv
    exact hv
  have ht := tendsto_max_values hlim hp hq
  have hl := ge_of_tendsto ((hF.tendsto _).comp ht) (Eventually.of_forall fun i => (h i).2)
  have h₀ : 0 ≤ s q := ge_of_tendsto ht (Eventually.of_forall fun i => (h i).1.le)
  refine ⟨h₀.lt_of_ne ?_, hl⟩
  intro hz
  have hh := (hε k).trans_le hl
  simp [F, ← hz, show n ≠ 0 by omega] at hh

end KneserPoulsen
