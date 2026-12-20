module

public import KneserPoulsen.TraceFunctional

/-!
The two estimates of §6.4 on the full admissible closure.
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



variable {α β : ℝ} {a : C(Sphere n, ℝ)}
  (hα : IsGreatest {x : ℝ | (equalEigenvalues n n 1).IsRoot x} α)

include hα

theorem extended_weight (hs : s ∈ closure (hu.model hp hg hn).admissible) :
    let M := hu.model hp hg hn
    let k : C(Sphere n, ℝ) := ⟨M.ratio,hu.continuous_ratio hp hg hn⟩
    hu.traceIntegral hp hg hn s (k * (1+s^2)) ≤ weightConstant n α * M.B (dVg u) s := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  let k : C(Sphere n, ℝ) := ⟨M.ratio,hu.continuous_ratio hp hg hn⟩
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hx : M.afterShift f := ⟨0,fun i => by simpa using hf i⟩
  have h₁ := hu.trace_limit hp hg hn hx ht (((ht.pow 2).const_add 1).const_mul k)
  have hl := hu.model_linear hp hg hn
  have h₂ := (M.extend_tendsto hl (M.cost_regular (dVg u) hl (hu.lineVariation hp hg hn))
    hf ht).const_mul (weightConstant n α)
  refine le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun i => ?_)
  simpa [k] using hu.smooth_weight hp hg hn hα (hf i)

theorem extended_positive (hs : s ∈ closure (hu.model hp hg hn).admissible)
    (ha : a ∈ heights u) (hβ : hu.CurvatureBound a β)
    (k : C(Sphere n, ℝ)) (hk : ∀ x, 0 ≤ k x) :
    let M := hu.model hp hg hn
    let d : C(Sphere n, ℝ) := ⟨hu.length a,hu.length_continuous ha⟩
    (β-α) * hu.traceIntegral hp hg hn s (k*d) -
      (2*(n:ℝ)+1) * M.variation (dVg u) s (k*d) ≤
      M.mixedVariation (dVg u) s 0 a k := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  let d : C(Sphere n, ℝ) := ⟨hu.length a,hu.length_continuous ha⟩
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hx : M.afterShift f := ⟨0,fun i => by simpa using hf i⟩
  have h₁ := (hu.trace_limit hp hg hn hx ht (tendsto_const_nhds (x := k*d))).const_mul (β-α)
  have h₂ := (M.variation_limit (dVg u) hl hv hd hx ht
    (tendsto_const_nhds (x := k*d))).const_mul (2*(n:ℝ)+1)
  have h₃ := M.mixed_limit (dVg u) hl hv hd hb 0 ha hx ht (tendsto_const_nhds (x := k))
  simp only [zero_smul,zero_add] at h₃
  exact le_of_tendsto_of_tendsto (h₁.sub h₂) h₃
    (Eventually.of_forall fun i => hu.smooth_positive hp hg hn hα (hf i) ha hβ k hk)

end StrictSupport
end KneserPoulsen
