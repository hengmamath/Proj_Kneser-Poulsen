module

public import KneserPoulsen.ObserverLaplace

/-!
Construction of the complete variation data for a feasible observer height, without a projection assumption.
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

open Observer

variable {hu : StrictSupport u} {a s : C(Sphere n, ℝ)} {Q : C(Sphere n, Space (n+1))}
  {β δ : ℝ}

namespace ObserverGeometry

variable (ho : hu.ObserverGeometry p a Q β δ)
  (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1)))

include ho

variable (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

include hp hg hn

theorem variations {α : ℝ} (hα : IsGreatest {t : ℝ | (equalEigenvalues n n 1).IsRoot t} α)
    (P : AdmissibleHeights n) (hB : P.B = (hu.model hp hg hn).B (dVg u))
    (v : Space (n+1)) (hs : s ∈ closure (hu.model hp hg hn).admissible)
    (hs' : ∀ x, s x ≤ obstacleHeight a Q v x) :
    ObserverVariations P a Q α β δ v s := by
  let M := hu.model hp hg hn
  let Y := obstacleHeight a Q v - s
  have hy (x : Sphere n) : 0 ≤ Y x := sub_nonneg.mpr (hs' x)
  have hd := hu.length_continuous ho.smooth
  have hw := hu.continuous_ratio hp hg hn
  have hg' (x : Sphere n) : κ v * a x - ⟪v, Q x⟫ = s x + Y x :=
    (add_sub_cancel _ _).symm
  obtain ⟨μ,ν,hμ,hν,h₁,h₂,hw',hm⟩ := hu.lemma_6_4 hp hg hn hα hs
  have hβ : hu.CurvatureBound a β := ho.second
  have hp' := hm ho.smooth hβ Y hy
  intro e
  obtain ⟨d,b,h₃,h₄,h₅,h₆⟩ := ho.lemma_9_2 e hp hg hn hs v
  rw [h₂] at h₄
  have he := ho.extended_metric e hp hg hn hs
  dsimp only at he
  rw [h₁] at he
  rw [hB]
  refine ⟨d,h₃,⟨{ μ := μ
                  ν := ν
                  s := s
                  Y := Y
                  d := hu.length a
                  w := M.ratio
                  gap := hg'
                  nonneg := hy
                  integrable_gap := Y.continuous.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
                  height := hu.abs_le_length ho.smooth
                  ratio := fun x => Ioc_subset_Icc_self (M.ratio_range (hu.model_linear hp hg hn) x)
                  int_old := (hw.mul (continuous_const.add (s.continuous.pow 2))).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
                  int_new := (hw.mul (continuous_const.add (a.continuous.pow 2))).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
                  int_gap := (Y.continuous.mul hd).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
                  weight := hw'
                  metric := metricTerm M (dVg u) s a Q e
                  mixed := M.mixedVariation (dVg u) s 0 a Y
                  metric_bound := ?_
                  mixed_bound := hp'
                  trial := fun t => M.B (dVg u) (s-t • Y)
                  first := h₄
                  second := b
                  derivative := h₅
                  laplace := h₆ },rfl,rfl⟩⟩
  simpa [metricTerm,M] using he

end ObserverGeometry
end StrictSupport
end KneserPoulsen
