module

public import KneserPoulsen.RelaxedBoundary

/-!
From a measure recovery criterion to the lower variations at a minimizing height.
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



variable {ε a b : ℝ}

theorem recovery_data (hε : 0 ≤ ε) (hab : a ≤ b) (h : hu.recoveryLaw hp hg hn ε b) :
    let := hu.volume_finite
    let M := hu.model hp hg hn
    let B := correctedCost (M.B (dVg u)) (heightIntegral (dVg u)) ε
    ∃ f : C(Sphere n, ℝ) → Sphere n → ℝ,
      (∀ w ∈ M.relaxedClass ε a, ∃ μ ν : Measure (Sphere n), IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
        (∀ ψ, SmoothTest ψ → HasDerivAt (fun σ : ℝ => B (w - σ • ψ))
          ((∫ θ, ψ θ ∂μ) - ∫ θ, ψ θ ∂ν) 0) ∧
        ∀ᵐ θ ∂dVg u, f w θ - ε =
          (μ.rnDeriv (dVg u) θ).toReal - (ν.rnDeriv (dVg u) θ).toReal) ∧
      ∀ w ∈ M.relaxedClass ε a, (∀ᵐ θ ∂dVg u, ε ≤ f w θ) → w ∈ M.closedClass ε := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  have hf := hu.regular_frames hp hg hn
  change M.RecoveryLaw (dVg u) ε b at h
  unfold SmoothShifts.RecoveryLaw at h
  choose! μ ν hμ hν hpair hrec using h
  have H := M.relaxedClass_mono hf.unit hε hab
  refine ⟨fun w x => ε + (((μ w).rnDeriv (dVg u) x).toReal -
    ((ν w).rnDeriv (dVg u) x).toReal),?_,?_⟩
  · intro w hw
    refine ⟨μ w,ν w,hμ _ (H hw),hν _ (H hw),fun ψ hψ => ?_,.of_forall fun _ => ?_⟩
    · rw [← hpair w (H hw)]
      exact M.derivative_lower (dVg u) hf hl hv hd hε hw (hu.smooth_test_mem hψ)
    · exact add_sub_cancel_left _ _
  · intro w hw he
    apply hrec w (H hw)
    filter_upwards [he] with x hx
    linarith

theorem local_shift (hε : 0 ≤ ε) (hab : a < b) (s : C(Sphere n, ℝ)) :
    let M := hu.model hp hg hn
    ∀ᶠ p : C(Sphere n, ℝ) × ℝ in 𝓝 s ×ˢ 𝓝[≥] 0,
      p.1 ∈ M.relaxedClass ε a → p.1 + p.2 • M.z ∈ M.relaxedClass ε b := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hf := hu.regular_frames hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have ht : ∀ᶠ r : ℝ in 𝓝[≥] 0, ∀ w ∈ M.relaxedClass ε a, ‖w‖ ≤ ‖s‖+1 →
      w + r • M.z ∈ M.relaxedClass ε b :=
    mem_nhdsWithin_of_mem_nhds (M.stable_add hf hl hb hε hab (‖s‖+1) M.z_smooth)
  have hs : ∀ᶠ w : C(Sphere n, ℝ) in 𝓝 s, ‖w‖ ≤ ‖s‖+1 :=
    (continuous_norm.tendsto s).eventually_le_const (lt_add_one _)
  exact eventually_prod_iff.mpr ⟨_,hs,_,ht,fun {_} hw {_} hr h => hr _ h hw⟩

theorem parameter_relaxed (hε : 0 ≤ ε) (hb₀ : 0 < b)
    (hs : s ∈ (hu.model hp hg hn).closedClass ε) :
    ∀ᶠ x in 𝓝 0, s + hu.parameterMap (timeAxis p) s x ∈ (hu.model hp hg hn).relaxedClass ε b := by
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hf := hu.regular_frames hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hm (v : Space (n+3)) : hu.parameterHeight (timeAxis p) v ∈ M.smooth := by
    rw [hu.parameterHeight_def]
    exact M.add_smooth hl (M.smul_smooth hl M.z_smooth _) (hu.spatialHeight_mem _ _)
  have hs' : s ∈ M.relaxedClass ε 0 := by rw [M.relaxedClass_zero]; exact hs
  exact M.stable_family hf hl hb hε hb₀ hs' (hu.parameterMap_def (timeAxis p) s) hm

end StrictSupport
end KneserPoulsen
