module

public import KneserPoulsen.RaisedHeight
public import KneserPoulsen.LocalCost

/-!
§10.4. Expressing both costs in the same round measure

We normalize the integrands so that the old one integrates to the full
round area, as required by LocalCost.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

def roundCost (hu : StrictSupport u) (p : Space (n+1)) (s : C(Sphere n, ℝ)) (x : Sphere n) : ℝ :=
  (area n).real univ * (volumeFactor u x.val n * hu.primitive p s x)

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

include hp hg hn in
theorem roundCost_integrable {s : C(Sphere n, ℝ)} (hs : s ∈ heights u) :
    Integrable (hu.roundCost p s) (area n) := by
  have hi := (hu.model_cost_integrable hp hg hn hs).2.1
  rw [dVg, integrable_withDensity_iff_integrable_smul'
    hu.volume_continuous.measurable.ennreal_ofReal (Eventually.of_forall
      fun _ => ENNReal.ofReal_lt_top)] at hi
  simp only [ENNReal.toReal_ofReal (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere _) _).le,
    smul_eq_mul] at hi
  exact hi.const_mul _

theorem roundCost_integral (s : C(Sphere n, ℝ)) :
    (∫ x, hu.roundCost p s x ∂area n) =
    (area n).real univ * ∫ x, hu.primitive p s x ∂dVg u := by
  rw [dVg, integral_withDensity_eq_integral_toReal_smul
    hu.volume_continuous.measurable.ennreal_ofReal (Eventually.of_forall
      fun _ => ENNReal.ofReal_lt_top)]
  simp only [roundCost, ENNReal.toReal_ofReal (hu.volumeFactor_pos
    (ne_zero_of_mem_unit_sphere _) _).le, smul_eq_mul, integral_const_mul]

include hp hg hn

theorem roundCost_eq {s : C(Sphere n, ℝ)} (hs : s ∈ heights u) :
    (∫ x, hu.roundCost p s x ∂area n) / (area n).real univ =
      (hu.model hp hg hn).smoothCost (dVg u) s := by
  rw [hu.roundCost_integral, mul_div_cancel_left₀ _ (area_univ_pos n).ne',
    (hu.model_cost_integrable hp hg hn hs).2.2]

theorem roundCost_mass :
    (∫ x, hu.roundCost p (hu.ambientHeight 0) x ∂area n) = (area n).real univ := by
  rw [hu.roundCost_integral, hu.primitive_total hp hg _ (by omega), mul_one]

theorem roundCost_origin (x : Sphere n) :
    hu.roundCost p (hu.ambientHeight 0) x = volumeFactor u x.val n * areaDensity u p 0 x := by
  rw [roundCost, hu.primitive_eq hp hg _ (by omega), mul_left_comm,
    mul_div_cancel₀ _ (area_univ_pos n).ne']

omit hp hg hn in
theorem roundCost_unchanged (k : ℕ) (x : Sphere n) (hlt : u x.val / r u x.val < Lift.L k) :
    hu.roundCost p (hu.ambientHeight 0) x = hu.roundCost p (hu.raised k) x := by
  have hx := ne_zero_of_mem_unit_sphere x
  have h₁ : SmoothOne (extension u (hu.ambientHeight 0)) := hu.ambient_mem _
  have h₂ : SmoothOne (extension u (hu.raised k)) := hu.raised_mem _
  have hz : SmoothOne (extension u (hu.ambientHeight (timeAxis p))) := hu.ambient_mem _
  unfold roundCost primitive
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [density, extension_line]
  rw [(hu.basisAt x).jet_line h₁ hz hx hu, (hu.basisAt x).jet_line h₂ hz hx hu,
    hu.extension_origin, hu.extension_raised, (hu.basisAt x).compose_jet_eq hu hx k hlt]

end StrictSupport
end KneserPoulsen
