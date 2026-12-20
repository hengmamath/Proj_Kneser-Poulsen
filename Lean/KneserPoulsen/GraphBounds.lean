module

public import KneserPoulsen.WeakGraphLimit

/-!
Uniform integrable bounds and setwise continuity for the graph densities.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

open Annulus WeakJacobian
open scoped NNReal ENNReal

theorem measurable_density (hs : s ∈ G.domain b) (t : ℝ) :
    AEStronglyMeasurable (G.density t s) (base n) :=
  local_measurable (K := 2) (G := G.integrand t s) volume (compact_shell n)
    (G.joint_integrand continuousOn_const continuousOn_fst (fun _ _ => hs)
      (fun _ h => Annulus.ne_zero h.1) continuousOn_const continuousOn_snd) (G.lipschitz hs)

theorem uniform_density_bound (T : Set ℝ) (hT : IsCompact T) :
    ∃ C : ℝ, ∀ t ∈ T, ∀ s ∈ G.domain b, ∀ᵐ y ∂base n, ‖G.density t s y‖ ≤ C := by
  let D := closedBall (0 : Space (n+1) →L[ℝ] Space (n+1)) (2:ℝ)
  have hD : IsCompact D := isCompact_closedBall _ _
  have hc := hT.prod ((G.compact b).prod ((compact_shell n).prod hD))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (G.joint_integrand continuousOn_snd.fst continuousOn_snd.snd.fst (fun _ h => h.2.1)
      (fun _ h => Annulus.ne_zero h.2.2.1) continuousOn_fst continuousOn_snd.snd.snd)
  refine ⟨C,fun t ht s hs => ?_⟩
  filter_upwards [ae_shell n] with y hy
  have hd : ‖fderiv ℝ (G.P s) y‖ ≤ 2 := by
    simpa only [NNReal.coe_ofNat] using norm_fderiv_le_of_lipschitz ℝ (G.lipschitz hs) (x₀ := y)
  exact hC (t,s,y,fderiv ℝ (G.P s) y) ⟨ht,hs,hy,by
    simpa [D] using hd⟩

theorem integrable_density (hs : s ∈ G.domain b) (t : ℝ) : Integrable (G.density t s) (base n) := by
  obtain ⟨C,hC⟩ := G.uniform_density_bound {t} isCompact_singleton
  exact (integrable_const C).mono' (G.measurable_density hs _) (hC _ rfl s hs)

theorem integrable_pairing (hs : s ∈ G.domain b) (k : C(Sphere n,ℝ)) (t : ℝ) :
    Integrable (fun y => k (G.point s y) * G.density t s y) (base n) := by
  have hm : Measurable (G.point s) :=
    direction_measurable.comp (G.lipschitz hs).continuous.measurable
  exact (G.integrable_density hs t).bdd_mul
    (k.continuous.measurable.comp hm).aestronglyMeasurable
    (Eventually.of_forall fun _ => k.norm_coe_le_norm _)

theorem continuous_set (t : ℝ) {U : Set (Space (n+1))} (hU : MeasurableSet U) :
    ContinuousOn (fun s => ∫ y in U, G.density t s y ∂base n) (G.domain b) := by
  have hc := G.weak_density continuousOn_id (mapsTo_id (G.domain b)) (continuousOn_const (c := t))
    ((integrable_const (μ := base n) (1:ℝ)).indicator hU)
  have he (s : C(Sphere n,ℝ)) (y : Space (n+1)) :
      U.indicator (fun _ => (1:ℝ)) y * G.density t s y = U.indicator (G.density t s) y := by
    by_cases hy : y ∈ U <;> simp [hy]
  simpa only [id_eq,he,integral_indicator hU] using hc

end GraphFamily
end StrictSupport
end KneserPoulsen
