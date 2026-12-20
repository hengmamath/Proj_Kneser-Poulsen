module

public import KneserPoulsen.PerturbedHeights

/-!
§5. Integration of estimates for the signed densities

The test function is arbitrary and continuous. The constants only use
its uniform norm and a common positive lower bound on z.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}

open MeasureTheory

variable (m : Measure (Sphere n)) [IsFiniteMeasure m]

def raw (s : C(Sphere n, ℝ)) (x : Sphere n) : ℝ :=
  jetDensity (P.frame x) (P.γ x) (P.jet s x)

theorem test_integrable (hs : s ∈ P.smooth) (k : C(Sphere n, ℝ)) :
    Integrable (fun x => k x * P.raw s x) m :=
  (k.continuous.mul (P.continuous_density _ hs)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem test_bound {f : Sphere n → ℝ} {b M : ℝ} (hb : 0 < b) (hb' : ∀ x, b ≤ P.z x)
    (hs : s ∈ P.smooth) (hf : ∀ x, |f x| ≤ M * P.raw s x)
    (k : C(Sphere n, ℝ)) :
    |∫ x, k x * f x ∂m| ≤ (M / b) * ‖k‖ * P.smoothMass m s := by
  rw [← Real.norm_eq_abs, smoothMass, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((P.integrable_density m hs).const_mul _)
  refine Eventually.of_forall fun x => ?_
  have ha : |k x| ≤ b⁻¹ * ‖k‖ * P.z x := by
    refine ((Real.norm_eq_abs _).symm.trans_le (k.norm_coe_le_norm x)).trans ?_
    rw [mul_right_comm]
    refine (one_mul ‖k‖).symm.trans_le ?_
    exact mul_le_mul_of_nonneg_right ((inv_mul_cancel₀ hb.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hb' x) (inv_nonneg.mpr hb.le))) (by positivity)
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul ha (hf x) (abs_nonneg _) (by have := P.positive x; positivity)).trans_eq ?_
  change _ = _ * (P.z x * P.raw s x)
  ring

theorem oneForm_bound {b M : ℝ} (hb : 0 < b) (hb' : ∀ x, b ≤ P.z x)
    (hs : s ∈ P.smooth) (hw : ∀ x, |P.raw w x| ≤ M * P.raw s x) (k : C(Sphere n, ℝ)) :
    |P.oneForm m w k| ≤ (M / b) * ‖k‖ * P.smoothMass m s :=
  P.test_bound m hb hb' hs hw k

theorem oneForm_difference {b M : ℝ} (hb : 0 < b) (hb' : ∀ x, b ≤ P.z x)
    {u : C(Sphere n, ℝ)} (hs : s ∈ P.smooth) (hw : w ∈ P.smooth) (hu : u ∈ P.smooth)
    (he : ∀ x, |P.raw w x - P.raw u x| ≤ M * P.raw s x) (k : C(Sphere n, ℝ)) :
    |P.oneForm m w k - P.oneForm m u k| ≤ (M / b) * ‖k‖ * P.smoothMass m s := by
  have h := P.test_bound m hb hb' hs he k
  simp_rw [mul_sub] at h
  rw [integral_sub (P.test_integrable m hw k) (P.test_integrable m hu k)] at h
  exact h

end SmoothShifts
end KneserPoulsen
