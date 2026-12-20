module

public import KneserPoulsen.HeightValue
public import KneserPoulsen.SmallShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# §8.4. Smallness of the affine correction and the depth bound
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace KneserPoulsen

variable {n : ℕ}

/-- The continuous linear functional for the integral in Bε. The measure
is the volume measure of the fixed geometry, not necessarily round area. -/
def heightIntegral (μ : Measure (Sphere n)) [IsFiniteMeasure μ] :
    C(Sphere n, ℝ) →L[ℝ] ℝ := by
  have hi (s : C(Sphere n, ℝ)) : Integrable s μ :=
    s.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let J : C(Sphere n, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun s => ∫ θ, s θ ∂μ
      map_add' := fun s t => integral_add (hi s) (hi t)
      map_smul' := fun r s => integral_const_mul r s }
  refine J.mkContinuous (μ.real univ) fun s => ?_
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall s.norm_coe_le_norm)

theorem heightIntegral_apply (μ : Measure (Sphere n)) [IsFiniteMeasure μ]
    (s : C(Sphere n, ℝ)) : heightIntegral μ s = ∫ θ, s θ ∂μ := rfl

def correctedCost (B : C(Sphere n, ℝ) → ℝ) (J : C(Sphere n, ℝ) →L[ℝ] ℝ)
    (ε : ℝ) (s : C(Sphere n, ℝ)) : ℝ := B s + ε * J s

theorem correction_bound (J : C(Sphere n, ℝ) →L[ℝ] ℝ) {s : C(Sphere n, ℝ)}
    {ε K : ℝ} (hε : 0 < ε) (hs : ‖s‖ ≤ K * ε ^ ((-1 : ℝ) / ((n : ℝ) + 1))) :
    |ε * J s| ≤ ‖J‖ * K * ε ^ ((n : ℝ) / ((n : ℝ) + 1)) := by
  rw [abs_mul, abs_of_pos hε, ← Real.norm_eq_abs]
  calc
    _ ≤ ε * (‖J‖ * (K * ε ^ ((-1 : ℝ) / ((n : ℝ) + 1)))) :=
      mul_le_mul_of_nonneg_left ((J.le_opNorm s).trans
        (mul_le_mul_of_nonneg_left hs (norm_nonneg _))) hε.le
    _ = ‖J‖ * K * (ε ^ (1 : ℝ) * ε ^ ((-1 : ℝ) / ((n : ℝ) + 1))) := by
      rw [Real.rpow_one]
      ring
    _ = _ := by
      rw [← Real.rpow_add hε, show 1 + (-1 : ℝ) / ((n : ℝ) + 1) =
        (n : ℝ) / ((n : ℝ) + 1) by field_simp; ring]

theorem uniform_small_correction (hn : 0 < n) (J : C(Sphere n, ℝ) →L[ℝ] ℝ)
    {ε : ℕ → ℝ} (hp : ∀ k, 0 < ε k) (hε : Tendsto ε atTop (𝓝 0))
    {C : ℕ → Set C(Sphere n, ℝ)} {K : ℝ}
    (hbound : ∀ k, ∀ s ∈ C k, ‖s‖ ≤ K * ε k ^ ((-1 : ℝ) / ((n : ℝ) + 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ s ∈ C k, |ε k * J s| < δ := by
  have h : 0 < (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have ht := (hε.rpow_const_nhds_zero h).const_mul (‖J‖ * K)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with k hk
  intro s hs
  exact (correction_bound J (hp k) (hbound k s hs)).trans_lt hk

/-- A uniform lower bound on the height itself whenever the uncorrected
cost is bounded strictly below one. This is the needed direction of §7.2. -/
theorem depth_bound_of_cap (hn : 0 < n) {b : ℝ} (hb : b < 1) :
    ∃ M : ℝ, ∀ x : ℝ, capFraction n x ≤ b → M ≤ x := by
  obtain ⟨M, hM⟩ := ((tendsto_capFraction_atBot hn).eventually (lt_mem_nhds hb)).exists
  refine ⟨M, fun x hx => le_of_not_gt ?_⟩
  intro h
  exact not_lt_of_ge ((capFraction_antitone hn h.le).trans hx) hM

end KneserPoulsen
