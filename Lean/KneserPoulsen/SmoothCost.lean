module

public import KneserPoulsen.SmoothShifts
public import KneserPoulsen.RayFubini

/-!
# The double integral defining B on smooth heights

The lower bound on the shift direction follows from strict positivity
of z. Uniform bounds on frame representatives and smooth jets suffice to
pass between the order in (sphB) and the local order in (normalmass).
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

variable (P : SmoothShifts n) {s : C(Sphere n, ℝ)}

def data (s : C(Sphere n, ℝ)) (p : Sphere n) : Ray.Data n :=
  (P.frame p, P.z p * P.γ p, P.jet s p, P.jet P.z p)

def bounded (s : C(Sphere n, ℝ)) : Prop := ∃ M : ℝ, ∀ p, ‖P.data s p‖ ≤ M

theorem shift_integrand (hs : s ∈ P.smooth) (ht : 0 ≤ t) (p : Sphere n) :
    Ray.integrand (P.data s p) t = P.density (s + t • P.z) p := by
  rw [density, P.shift_jet s hs t ht]
  change jetDensity (P.frame p) (P.z p * P.γ p) (P.jet s p + t • P.jet P.z p) = _
  rw [jetDensity, jetDensity, mul_div_assoc, mul_assoc]

theorem compact_representation (hz : ∀ p, (P.jet P.z p).1 0 = P.z p) (hb : P.bounded s) :
    ∃ K : Set (Ray.Data n), IsCompact K ∧ (∀ q ∈ K, q.2.2.2.1 ≠ 0) ∧ ∀ p, P.data s p ∈ K := by
  obtain ⟨M, hm⟩ := hb
  obtain ⟨δ, hδ, hd⟩ := isCompact_univ.exists_forall_le' P.z.continuous.continuousOn
    (fun p _ => P.positive p)
  refine Ray.compact_data hδ hm ?_
  intro p
  have h := PiLp.norm_apply_le (P.jet P.z p).1 0
  rw [hz, Real.norm_eq_abs, abs_of_pos (P.positive p)] at h
  exact (hd p (mem_univ p)).trans h

variable (m : Measure (Sphere n))

def smoothMass (s : C(Sphere n, ℝ)) : ℝ := ∫ p, P.density s p ∂m

def smoothCost (s : C(Sphere n, ℝ)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), P.smoothMass m (s + t • P.z)

def localCost (s : C(Sphere n, ℝ)) (p : Sphere n) : ℝ :=
  ∫ t in Ioi (0 : ℝ), P.density (s + t • P.z) p

theorem smoothCost_nonneg (hs : s ∈ P.admissible) : 0 ≤ P.smoothCost m s :=
  P.B_nonneg m hs

theorem cost_integrable [IsFiniteMeasure m]
    (hz : ∀ p, (P.jet P.z p).1 0 = P.z p) (hs : s ∈ P.smooth) (hb : P.bounded s) :
    IntegrableOn (fun t : ℝ => P.smoothMass m (s + t • P.z)) (Ioi 0) volume ∧
      Integrable (P.localCost s) m ∧ P.smoothCost m s = ∫ p, P.localCost s p ∂m := by
  obtain ⟨K, hK, hV, hmem⟩ := P.compact_representation hz hb
  have hm (t : ℝ) (ht : 0 ≤ t) : Measurable (fun p => Ray.integrand (P.data s p) t) := by
    simp_rw [P.shift_integrand hs ht]
    exact (P.z.continuous.mul (P.continuous_density _ (P.translate _ hs _ ht))).measurable
  obtain ⟨hi, hj, he⟩ := Ray.sphere_ray_swap (by have := P.dimension; omega) hK hV hmem hm m
  have hf : EqOn (fun t => ∫ p, Ray.integrand (P.data s p) t ∂m)
      (fun t => P.smoothMass m (s + t • P.z)) (Ioi 0) := by
    intro t ht
    simp only [P.shift_integrand hs (le_of_lt ht), smoothMass]
  have hg : (fun p => ∫ t in Ioi (0 : ℝ), Ray.integrand (P.data s p) t) = P.localCost s := by
    funext p
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => P.shift_integrand hs (le_of_lt ht) p
  refine ⟨hi.congr_fun hf measurableSet_Ioi, hg ▸ hj, ?_⟩
  rw [smoothCost, ← setIntegral_congr_fun measurableSet_Ioi hf, he, ← hg]

end SmoothShifts
end KneserPoulsen
