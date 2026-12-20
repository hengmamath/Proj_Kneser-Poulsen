module

public import KneserPoulsen.PolarDet

/-!
Recovering round area from Euclidean volume

The radial integration factor 1/(n+1) cancels the normalization in
Measure.toSphere. This is the measure used in the main theorems.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory WithLp
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace Stokes

open scoped Real

theorem integrate_radial_box (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    (∫ x in Icc (head 0 a) (head 1 b), (x 0) ^ n * f (x ∘ Fin.succ)) =
      1 / (n + 1 : ℝ) * ∫ y in Icc a b, f y := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
  have h : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have he (z : ℝ × (Fin n → ℝ)) : e z = head z.1 z.2 := by
    change Fin.insertNth (α := fun _ => ℝ) (0 : Fin (n+1)) z.1 z.2 = _
    exact Fin.insertNth_zero' _ _
  have hp : e ⁻¹' Icc (head 0 a) (head 1 b) = Icc 0 1 ×ˢ Icc a b := by
    ext z
    simp only [mem_preimage, mem_Icc, mem_prod, he, head_le]
    tauto
  rw [← h.setIntegral_preimage_emb e.measurableEmbedding, hp, Measure.volume_eq_prod]
  simp only [he, head_zero, head_tail]
  rw [setIntegral_prod_mul (fun t : ℝ => t ^ n) f, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]

theorem integrate_sector (F : Sphere n → ℝ) (hf : Continuous F) :
    (∫ x, F x ∂area n) =
      (n+1 : ℝ) * ∫ z in (@toLp 2 (Fin (n+1) → ℝ)) ⁻¹' sector (univ : Set (Sphere n)),
        F (direction (toLp 2 z)) := by
  have he : MeasurableEmbedding (@toLp 2 (Fin (n+1) → ℝ)) :=
    (PiLp.continuous_toLp _ _).measurableEmbedding (WithLp.toLp_injective _)
  have hs := area_sector (n := n) MeasurableSet.univ
  rw [Measure.restrict_univ] at hs
  rw [hs, integral_smul_measure, integral_map direction_measurable.aemeasurable
    hf.aestronglyMeasurable, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one, smul_eq_mul,
    ← (PiLp.volume_preserving_toLp (Fin (n+1))).setIntegral_preimage_emb he]

namespace PolarBox

variable (P : PolarBox n)

theorem cone_integral (F : Sphere n → ℝ) :
    (∫ z in P.cone '' P.domain, F (direction (toLp 2 z))) =
      1 / (n+1 : ℝ) * ∫ y in Icc P.a P.b, roundJacobian P.point y * F (P.point y) := by
  have hm : MeasurableSet P.domain := openBox_measurable _ _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun x _ => (P.cone_smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    P.cone_inj, ← integrate_radial_box P.a P.b
      (fun y => roundJacobian P.point y * F (P.point y)),
    ← setIntegral_congr_set (openBox_ae (head 0 P.a) (head 1 P.b))]
  apply setIntegral_congr_fun hm
  intro x hx
  obtain ⟨r,y,rfl⟩ := exists_head x
  obtain ⟨hr,hy⟩ := head_mem_openBox.mp hx
  simp only [P.cone_abs_det hr.1 hy, P.cone_direction hr.1, smul_eq_mul, head_zero, head_tail,
    mul_assoc]

theorem angular_integral (F : Sphere n → ℝ) (hf : Continuous F) :
    (∫ y in Icc P.a P.b, roundJacobian P.point y * F (P.point y)) =
      ∫ p, F p ∂area n := by
  rw [integrate_sector _ hf, ← setIntegral_congr_set P.cone_ae, P.cone_integral,
    ← mul_assoc, mul_one_div_cancel (by positivity : (n+1:ℝ) ≠ 0), one_mul]

def chart (P : PolarBox n) : RoundChart n :=
  ⟨P.a, P.b, P.le, P.point, P.smooth, P.boundary, P.angular_integral⟩

end PolarBox
end Stokes
end KneserPoulsen
