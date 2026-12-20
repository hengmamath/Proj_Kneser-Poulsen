module

public import KneserPoulsen.RadialWeight
public import KneserPoulsen.GraphEvaluation
public import KneserPoulsen.RoundChart

/-!
Radial disintegration of the weighted ambient volume and its compact support.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat Radial
open scoped ENNReal NNReal

namespace Annulus

def measure (n : ℕ) : Measure (Space (n+1)) :=
  volume.withDensity fun x => ENNReal.ofReal (weight n ‖x‖)

theorem map_direction (n : ℕ) : (measure n).map direction = area n := by
  classical
  ext S hS
  rw [measure,Measure.map_apply direction_measurable hS,
    withDensity_apply _ (direction_measurable hS),← lintegral_indicator (direction_measurable hS)]
  let F := fun p : Sphere n × ℝ => if p.1 ∈ S then ENNReal.ofReal (weight n p.2) else 0
  have hF : Measurable F :=
    Measurable.ite (measurable_fst hS)
      ((weight_continuous n).measurable.comp measurable_snd).ennreal_ofReal measurable_const
  have he (x : Space (n+1)) : (direction ⁻¹' S).indicator
      (fun x => ENNReal.ofReal (weight n ‖x‖)) x = F (direction x,‖x‖) := by
    by_cases hx : direction x ∈ S <;> simp [F,hx]
  simp_rw [he]
  rw [PointCap.lintegral_polar hF]
  have hh (x : Sphere n) :
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^n) * F (x,t)) = S.indicator (fun _ => 1) x := by
    by_cases hx : x ∈ S
    · simp only [F, hx, ite_true,indicator_of_mem hx,integral_weight]
    simp [F,hx]
  simp_rw [hh]
  rw [lintegral_indicator hS,setLIntegral_const,one_mul]

theorem integral (F : Sphere n → ℝ) (hF : Measurable F) :
    (∫ x : Space (n+1), weight n ‖x‖ * F (direction x)) = ∫ z, F z ∂area n := by
  have hm : Measurable (fun x : Space (n+1) => weight n ‖x‖) :=
    ((weight_continuous n).comp continuous_norm).measurable
  rw [← map_direction n, integral_map direction_measurable.aemeasurable hF.aestronglyMeasurable,
    measure, integral_withDensity_eq_integral_toReal_smul
      hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (weight_nonneg _ _),smul_eq_mul])

def shell (n : ℕ) := {y : Space (n+1) | ‖y‖ ∈ Icc (1/2 : ℝ) 4}

theorem compact_shell (n : ℕ) : IsCompact (shell n) :=
  (isCompact_closedBall (0 : Space (n+1)) 4).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) (fun y hy => by
      rw [mem_closedBall,dist_zero_right];exact hy.2)

theorem ne_zero {y : Space (n+1)} (hy : y ∈ shell n) : y ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hy.1)

def base (n : ℕ) := (volume : Measure (Space (n+1))).restrict (shell n)

instance finite (n : ℕ) : IsFiniteMeasure (base n) :=
  ⟨by rw [base,Measure.restrict_apply_univ];exact (compact_shell n).measure_lt_top⟩

theorem ae_shell (n : ℕ) : ∀ᵐ y ∂base n, y ∈ shell n :=
  ae_restrict_mem (compact_shell n).measurableSet

end Annulus
end KneserPoulsen
