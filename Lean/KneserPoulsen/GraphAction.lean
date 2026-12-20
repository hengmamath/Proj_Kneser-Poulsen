module

public import KneserPoulsen.SmoothGraphAction
public import KneserPoulsen.SignedVariation

/-!
The signed pushforward formula on the entire closed family and its domination by the shifted graph.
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

theorem action_smooth (hs : s ∈ G.smooth b) (k : C(Sphere n,ℝ)) :
    let := hu.volume_finite
    (hu.model hp hg hn).correctedVariation (dVg u) ε s k =
      ∫ y, k (G.point s y) * G.density 0 s y ∂base n := by
  let := hu.volume_finite
  let P := hu.model hp hg hn
  have h₁ : Integrable (fun z => k z * hu.density s z) (dVg u) :=
    (k.continuous.mul (hu.density_continuous hs.1.1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable k (dVg u) :=
    k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only
  rw [G.smooth_action hs,SmoothShifts.correctedVariation,P.variation_oneForm (dVg u)
    (hu.model_linear hp hg hn) (hu.lineVariation hp hg hn) hu.dense_heights hs.1.1,
    heightIntegral_apply,← integral_const_mul,
    show P.oneForm (dVg u) s k = ∫ z, k z * hu.density s z ∂dVg u from rfl,← integral_sub h₁ (h₂.const_mul ε)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by dsimp only;ring

theorem action (hs : s ∈ G.domain b) (k : C(Sphere n,ℝ)) :
    let := hu.volume_finite
    (hu.model hp hg hn).correctedVariation (dVg u) ε s k =
      ∫ y, k (G.point s y) * G.density 0 s y ∂base n := by
  let := hu.volume_finite
  let P := hu.model hp hg hn
  have hc : ContinuousOn (fun w => P.correctedVariation (dVg u) ε w k) (G.domain b) := by
    have h := (P.variation_relaxed (dVg u) (hu.regular_frames hp hg hn)
      (hu.model_linear hp hg hn) (hu.lineVariation hp hg hn) hu.dense_heights G.floor b k).neg
    simp only [Pi.neg_def,neg_neg] at h
    exact h.mono (fun _ hw => (G.domain_subset _ hw).1)
  have hd := G.continuous_action k 0
  exact le_antisymm
    (le_on_closure (s := G.smooth b) (fun _ h => (G.action_smooth h k).le) hc hd hs)
    (le_on_closure (s := G.smooth b) (fun _ h => (G.action_smooth h k).ge) hd hc hs)

theorem action_le (hr : (hu.model hp hg hn).Rollback b)
    (ht : t ∈ Icc (0:ℝ) b) (hs : s ∈ G.domain t) (k : C(Sphere n,ℝ)) (hk : ∀ z, 0 ≤ k z) :
    let := hu.volume_finite
    (hu.model hp hg hn).correctedVariation (dVg u) ε s k ≤
      ∫ y, k (G.point s y) * G.density t s y ∂base n := by
  have hb := G.monotone ht.2 hs
  dsimp only
  rw [G.action hb]
  exact integral_mono_ae (G.integrable_pairing hb k _) (G.integrable_pairing hb k _)
    ((G.dominates hr ht hs).mono fun _ h => mul_le_mul_of_nonneg_left h (hk _))

end GraphFamily
end StrictSupport
end KneserPoulsen
