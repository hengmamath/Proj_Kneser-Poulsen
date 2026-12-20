module

public import KneserPoulsen.ProfileSlope

/-!
A single forward shift controls every normalized interpolation coefficient.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open scoped RealInnerProductSpace

variable {B : Matrix (Fin n) (Fin n) ℝ} {u v w : HeightJet n} {L α β ρ : ℝ}


namespace DensitySamples

variable {R K r q : ℝ} {b : HeightJet n}

theorem length_bound (x : FirstJet n) : jetLength x ≤ 1+‖x‖ := by
  simpa [jetLength] using jetLength_add_le 0 x

def radius (n : ℕ) (R K : ℝ) := K + (n:ℝ)*K + n + 1 + R

theorem samples_bound (hn : 2 ≤ n) (hu : u ∈ admissibleJets B γ 0)
    (hx : ‖u.1‖ ≤ R) (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1)
    (hl : jetLength v.1 ≤ L) (hb : jetSize B b ≤ K) (hw : jetSize B w ≤ K)
    (hr : 2 * L * (6 * radius n R K) < r) :
    ‖samples (jetMatrix B (u+b)) (jetMatrix B w)‖ ≤ matrixForm n (jetPair B (u + r • v)) := by
  have hK := (jetSize_nonneg _ _).trans hw
  have hR := (norm_nonneg _).trans hx
  have hL := (jetLength_pos _).trans_le hl
  have hr' : 0 < r := lt_of_le_of_lt (by unfold radius; positivity) hr
  have hm := (matrixForm_direction le_rfl).nonneg (zeroFloor_iff.mp
    (strictJets_subset _ _ _ (strict_ambient_shift hn hu hv hr')))
  refine (pi_norm_le_iff_of_nonneg hm).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hm).mpr fun j => ?_
  let y := (jetMatrix B b + (i.val:ℝ) • jetMatrix B w, (j.val:ℝ) - jetLength u.1)
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hj : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hy : ‖y‖ ≤ radius n R K := by
    rw [Prod.norm_def]
    apply max_le
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact (add_le_add (max_le_iff.mp hb).1
        (mul_le_mul hi (max_le_iff.mp hw).1 (norm_nonneg _) (by positivity))).trans
          (by unfold radius; linarith)
    · refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (jetLength_pos _).le]
      unfold radius
      nlinarith [length_bound u.1]
  rw [Real.norm_eq_abs, samples, map_add, add_assoc]
  have he : jetPair B u + y =
      (jetMatrix B u + (jetMatrix B b + (i.val:ℝ) • jetMatrix B w),(j.val:ℝ)) :=
    Prod.ext rfl (show jetLength u.1 + ((j.val:ℝ) - jetLength u.1) = j.val by ring)
  rw [← he]
  exact forward_perturbation hn (zeroFloor_iff.mp hu) hv hl hy hr

def size (n : ℕ) (R K L r : ℝ) := (1+R+r*L)^(2*n+1) + R + K

theorem data_bound (hn : 2 ≤ n) (hγ : 0 < γ) (hu : u ∈ admissibleJets B γ 0)
    (hx : ‖u.1‖ ≤ R) (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1)
    (hl : jetLength v.1 ≤ L) (hb : jetSize B b ≤ K) (hw : jetSize B w ≤ K)
    (hr : 2 * L * (6 * radius n R K) < r) :
    data B γ (jetDensity B γ (u+r • v)) (u+b) w ∈ Metric.closedBall 0 (size n R K L r) := by
  have hK := (jetSize_nonneg _ _).trans hw
  have hR := (norm_nonneg _).trans hx
  have hL := (jetLength_pos _).trans_le hl
  have hr' : 0 < r := lt_of_le_of_lt (by unfold radius; positivity) hr
  have hq := ((strictJets_iff hγ le_rfl).mp (strict_ambient_shift hn hu hv hr')).2
  have hp : jetLength (u+r • v).1 ≤ 1+R+r*L := by
    refine (jetLength_add_le u.1 (r • v.1)).trans ?_
    rw [norm_smul,Real.norm_of_nonneg hr'.le]
    exact add_le_add ((length_bound _).trans (by linarith))
      (mul_le_mul_of_nonneg_left ((norm_lt_jetLength _).le.trans hl) hr'.le)
  have h0 : 0 ≤ (1+R+r*L)^(2*n+1) := by positivity
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  apply max_le
  · simp only [data,norm_smul,Real.norm_of_nonneg (div_nonneg hγ.le hq.le)]
    refine (mul_le_mul_of_nonneg_left (samples_bound hn hu hx hv hl hb hw hr)
      (div_nonneg hγ.le hq.le)).trans ?_
    have he : γ / jetDensity B γ (u+r • v) * matrixForm n (jetPair B (u+r • v)) =
        jetLength (u+r • v).1 ^ (2*n+1) := by
      rw [div_mul_eq_mul_div, div_eq_iff hq.ne', jetDensity]
      have hd := jetLength_pos (u+r • v).1
      field_simp
    rw [he]
    exact (pow_le_pow_left₀ (jetLength_pos _).le hp _).trans (by unfold size; linarith)
  · rw [Prod.norm_def]
    exact max_le ((norm_add_le _ _).trans ((add_le_add hx (max_le_iff.mp hb).2).trans
      (by unfold size; linarith))) ((max_le_iff.mp hw).2.trans (by unfold size; linarith))

end DensitySamples
end KneserPoulsen
