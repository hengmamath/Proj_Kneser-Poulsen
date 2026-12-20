module

public import KneserPoulsen.SmoothCost

/-!
# The exact tail identity and the first derivative in the shift direction

On any ray with continuous mass and an integrable positive tail, the
fundamental theorem of calculus supplies the derivative at all real
translations, including zero.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

open MeasureTheory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def rayCost (mass : E → ℝ) (z s : E) : ℝ :=
  ∫ t in Ioi (0 : ℝ), mass (s + t • z)

theorem rayCost_shift (mass : E → ℝ) (z s : E) (a : ℝ) :
    rayCost mass z (s + a • z) = ∫ t in Ioi a, mass (s + t • z) := by
  have he : (fun r : ℝ => a+r) ⁻¹' Ioi a = Ioi 0 := by
    ext r
    simp
  have h := (measurePreserving_add_left volume a).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding (fun r => mass (s + r • z)) (Ioi a)
  rw [he] at h
  simpa only [rayCost, add_smul, add_assoc] using h

theorem rayCost_drop (mass : E → ℝ) (z s : E)
    (hi : IntegrableOn (fun t : ℝ => mass (s + t • z)) (Ioi 0) volume) (ht : 0 ≤ t) :
    rayCost mass z s - rayCost mass z (s + t • z) = ∫ r in (0 : ℝ)..t, mass (s + r • z) := by
  rw [rayCost_shift]
  exact intervalIntegral.integral_Ioi_sub_Ioi hi ht

theorem rayCost_deriv (mass : E → ℝ) (z s : E)
    (hc : Continuous (fun t : ℝ => mass (s + t • z)))
    (hi : IntegrableOn (fun t : ℝ => mass (s + t • z)) (Ioi 0) volume) (a : ℝ) :
    HasDerivAt (fun t : ℝ => rayCost mass z (s + t • z)) (-mass (s + a • z)) a := by
  have he : (fun t : ℝ => rayCost mass z (s + t • z)) =
      fun t => rayCost mass z s - ∫ r in (0 : ℝ)..t, mass (s + r • z) := by
    funext t
    have h' : IntegrableOn (fun r : ℝ => mass (s + r • z)) (Ioi t) volume :=
      ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union hi).mono_set Ioi_subset_Ioc_union_Ioi
    rw [rayCost_shift, ← intervalIntegral.integral_Ioi_sub_Ioi' hi h', rayCost, sub_sub_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub _

theorem rayCost_deriv_zero (mass : E → ℝ) (z s : E)
    (hc : Continuous (fun t : ℝ => mass (s + t • z)))
    (hi : IntegrableOn (fun t : ℝ => mass (s + t • z)) (Ioi 0) volume) :
    HasDerivAt (fun t : ℝ => rayCost mass z (s + t • z)) (-mass s) 0 := by
  simpa only [zero_smul, add_zero] using rayCost_deriv mass z s hc hi 0

end KneserPoulsen
