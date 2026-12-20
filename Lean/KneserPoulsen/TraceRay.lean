module

public import KneserPoulsen.TraceGrowth

/-!
§6.4. The pointwise ray integral with the original weight constant.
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

open MeasureTheory Hyperbolic

variable (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)

include hα

theorem trace_ray (hn : 2 ≤ n) (hγ : 0 < γ) (hu : u ∈ admissibleJets B γ 0)
    (hv : jetMatrix B v = jetLength v.1 • (identityDirection n).1) (hv' : v.1 ≠ 0) :
    (jetLength u.1 ^ 2 / jetLength v.1) * jetTrace B γ u ≤ weightConstant n α *
      (∫ t in Ioi (0:ℝ), jetDensity B γ (u+t • v)) := by
  have hα' := (largest_root_bounds hn hα).2
  have hf := (Ray.jet_integral B γ u v (by omega) hv').1
  have hd := jetLength_pos u.1
  have hL := jetLength_pos v.1
  let a := jetLength u.1 / jetLength v.1
  let C := (1-α)*jetLength v.1/2^(2*n+1)*jetTrace B γ u
  have h₁ : IntegrableOn (fun t : ℝ => C*t) (Ioc 0 a) volume :=
    (continuous_const.mul continuous_id').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : Ioc 0 a ⊆ Ioi 0 := fun _ ht => ht.1
  have h₂ := setIntegral_mono_on h₁ (hf.mono_set hs) measurableSet_Ioc
    (fun _ ht => short_trace_lower hα hn hγ hu hv ht)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (div_pos hd hL).le,
    integral_id,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h₂
  have h₃ : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => jetDensity B γ (u+t • v) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      (jetDensity_bounds hn hγ le_rfl
        (strictJets_subset _ _ _ (strict_ambient_shift hn hu hv ht))).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (h₂.trans (setIntegral_mono_set hf h₃ (Eventually.of_forall hs)))
    (weightConstant_pos n hα').le)
  unfold weightConstant C
  have hpos := sub_pos.mpr hα'
  rw [show 2*n+2 = 2*n+1+1 by omega,pow_succ (2:ℝ) (2*n+1)]
  field_simp
  exact le_of_eq (by ring)

omit hα in
theorem first_coordinate_bound (x : FirstJet n) : 1 + (x 0)^2 ≤ jetLength x ^ 2 := by
  rw [jetLength_coordinates]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

namespace SmoothShifts

variable (P : SmoothShifts n) {s : C(Sphere n, ℝ)}

def traceDensity (s : C(Sphere n, ℝ)) (x : Sphere n) :=
  jetTrace (P.frame x) (P.γ x) (P.jet s x)

def ratio (x : Sphere n) := P.z x / jetLength (P.jet P.z x).1

omit hα in
theorem ratio_range (hl : P.LinearHeights) (x : Sphere n) : P.ratio x ∈ Ioc (0:ℝ) 1 := by
  have hp := P.positive x
  have he := first_coordinate_bound (P.jet P.z x).1
  rw [hl.height] at he
  have hd := jetLength_pos (P.jet P.z x).1
  exact ⟨div_pos hp hd, (div_le_one hd).mpr (le_of_sq_le_sq (by linarith) hd.le)⟩

theorem local_trace_weight (hl : P.LinearHeights) (hb : P.FirstBound)
    (hs : s ∈ P.admissible) (x : Sphere n) :
    P.ratio x * (1+s x ^ 2) * P.traceDensity s x ≤ weightConstant n α * P.localCost s x := by
  have hx : (P.jet P.z x).1 ≠ 0 := by
    intro he
    exact (P.positive x).ne' ((hl.height x).symm.trans (by rw [he]; rfl))
  have ht := trace_ray hα P.dimension (P.factor x) (hs.2 x) (P.ambient x) hx
  have he := first_coordinate_bound (P.jet s x).1
  rw [hb.height _ hs] at he
  have hi : P.localCost s x = P.z x * (∫ t in Ioi (0:ℝ),
      jetDensity (P.frame x) (P.γ x) (P.jet s x + t • P.jet P.z x)) := by
    rw [localCost,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      rw [density,P.shift_jet s hs.1 t (le_of_lt ht)]
  rw [hi, mul_left_comm (weightConstant n α)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (P.positive x).le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (P.ratio_range hl x).1.le)
    (jetTrace_pos P.dimension (P.factor x) (hs.2 x)).le).trans_eq ?_
  unfold ratio
  ring

end SmoothShifts
end KneserPoulsen
