module

public import KneserPoulsen.SignedHessian

/-!
Boundary variation for the fixed support model from local relaxations of its obstacle class.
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

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}



def ObstacleRelaxation (k : ℕ) (s : C(Sphere n, ℝ)) : Prop :=
  let := hu.volume_finite
  let M := hu.model hp hg hn
  let ε := M.level k
  let B := correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε
  ∃ Q : Relaxations (M.closedClass ε) B s M.z ε,
    (∀ w : C(Sphere n, ℝ), M.variation (dVg u) s w =
      ε * heightIntegral (dVg u) w + ∫ x, w x ∂Q.residual) ∧
    ∀ᶠ x in 𝓝 0, s + hu.parameterMap (timeAxis p) s x ∈ Q.T

theorem variation_of_relaxation {c D : ℝ → ℝ} (hc : ∀ t, 0 < t → 0 < c t)
    (hD : hu.CausalConstants hp hg hn c D) {k : ℕ}
    (hs : s ∈ (hu.model hp hg hn).closedClass ((hu.model hp hg hn).level k))
    (h : hu.ObstacleRelaxation hp hg hn k s) :
    (hu.thresholdData hp hg hn c D hc).Variation k s := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  let T := hu.parameterMap (timeAxis p) s
  let G := fun x => s + T x
  have hG : HasFDerivAt G T 0 := T.hasFDerivAt.const_add _
  have ha := M.level_subset k hs
  obtain ⟨Q,hμ,ht⟩ := h
  obtain ⟨hf,he,_⟩ := hu.parameter_derivatives hp hg hn ha (M.level k)
  refine ⟨Q,hμ M.z,G,(continuous_const.add T.continuous),hG.differentiableAt,
    by simp [G],?_,ht,hf,?_,?_,hu.causal_hessian hp hg hn hD ha (M.level k)⟩
  · intro r
    change s + T (r • EuclideanSpace.single 0 1) = s + r • M.z
    rw [map_smul]
    unfold T
    rw [hu.parameterMap_time]
    rfl
  · intro v
    change fderiv ℝ (hu.parameterCost hp hg hn s (M.level k)) 0 v =
      ∫ θ, (fderiv ℝ G 0 v) θ ∂Q.residual
    rw [hG.fderiv,he,SmoothShifts.correctedVariation,hμ]
    exact add_sub_cancel_left _ _
  · have htrace := hu.signed_hessian hp hg hn ha (M.level k)
    dsimp only at htrace
    rw [hμ] at htrace
    exact htrace

theorem boundary_of_relaxation {c D : ℝ → ℝ} (hc : ∀ t, 0 < t → 0 < c t)
    (hD : hu.CausalConstants hp hg hn c D)
    (h : ∀ k, ∀ s ∈ boundaryHeights ((hu.thresholdData hp hg hn c D hc).C k),
      IsMinOn ((hu.thresholdData hp hg hn c D hc).Bε k)
        (boundaryHeights ((hu.thresholdData hp hg hn c D hc).C k)) s →
        hu.ObstacleRelaxation hp hg hn k s)
    (hb : let P := hu.thresholdData hp hg hn c D hc
      ∀ s ∈ P.A, ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        s + t • P.z ∈ frontier (obstacles (P.C k)) →
          BoundaryInput (P.C k) (P.Bε k) P.z (s + t • P.z)) :
    (hu.thresholdData hp hg hn c D hc).BoundaryConditions :=
  ⟨fun k s hs hm => hu.variation_of_relaxation hp hg hn hc hD hs.1 (h k s hs hm),hb⟩

end StrictSupport
end KneserPoulsen
