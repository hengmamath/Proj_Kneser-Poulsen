module

public import KneserPoulsen.SmoothCost
public import KneserPoulsen.AmbientRay

/-!
# Section 3.4 from the ray formula to B = 1

The remaining geometric input is stated as the change of area measure
under the direction map. The pointwise identity and Fubini supply the
local integrability needed to use that change of variables.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

open MeasureTheory
open scoped RealInnerProductSpace

variable (P : SmoothShifts n) {s : C(Sphere n, ℝ)}

theorem local_ambient (hs : s ∈ P.smooth) (p : Sphere n)
    (hz : (P.jet P.z p).1 0 = P.z p)
    (hw : jetMatrix (P.frame p) (P.jet s p) = jetLength (P.jet s p).1 • (identityDirection n).1)
    {κ a L l : ℝ} (hγ : P.γ p = massConstant n * κ)
    (hL : 0 < L) (hL' : ‖(P.jet P.z p).1‖ = L)
    (hl : ⟪(P.jet s p).1,(P.jet P.z p).1⟫ = l*L)
    (ha : jetLength (P.jet s p).1 + l = (L + jetLength (P.jet P.z p).1)*a) :
    P.localCost s p = (P.z p * κ / (L^(n+1) * a^n)) / (area n).real univ := by
  have h := Ray.normalmass (by have := P.dimension; omega) κ hL hL' hl hw (P.ambient p) ha
  rw [hz, ← hγ] at h
  rw [localCost, ← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [density, P.shift_jet s hs t (le_of_lt ht)]

theorem smoothCost_of_areaChange (m : Measure (Sphere n)) [IsFiniteMeasure m]
    (hz : ∀ p, (P.jet P.z p).1 0 = P.z p)
    (hs : s ∈ P.smooth) (hb : P.bounded s)
    (J : Sphere n → ℝ) (hJ : ∀ p, 0 ≤ J p)
    (he : ∀ p, P.localCost s p = J p / (area n).real univ)
    (Ω : Sphere n → Sphere n) (hΩ : Measurable Ω)
    (hm : Measure.map Ω (m.withDensity fun p => ENNReal.ofReal (J p)) = area n) :
    P.smoothCost m s = 1 := by
  obtain ⟨_, hi, h⟩ := P.cost_integrable m hz hs hb
  have hp := area_univ_pos n
  have hi' : Integrable J m := by
    have hf : (fun p => P.localCost s p * (area n).real univ) = J := by
      funext p
      rw [he, div_mul_cancel₀ _ hp.ne']
    rw [← hf]
    exact hi.mul_const _
  have h₁ := congrArg (fun μ : Measure (Sphere n) => μ univ) hm
  rw [Measure.map_apply hΩ MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h₁
  have h₂ : (∫ p, J p ∂m) = (area n).real univ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hJ) hi'.aestronglyMeasurable,
      h₁, measureReal_def]
  rw [h, show P.localCost s = fun p => J p / (area n).real univ from funext he,
    integral_div, h₂, div_self hp.ne']

end SmoothShifts
end KneserPoulsen
