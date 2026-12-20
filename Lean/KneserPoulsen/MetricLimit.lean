module

public import KneserPoulsen.ObserverMetric

/-!
Pass the metric bound to arbitrary admissible limits and differentiate the observer family.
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

theorem extended_metric (hs : s ∈ closure (hu.model hp hg hn).admissible) :
    let M := hu.model hp hg hn
    let q := fun i => component Q (e i)
    let k : C(Sphere n, ℝ) := ⟨M.ratio,hu.continuous_ratio hp hg hn⟩
    (-δ)*hu.traceIntegral hp hg hn s (k*(1+a^2)) ≤
      (∑ i, M.mixedVariation (dVg u) s 0 (q i) (q i)) - M.mixedVariation (dVg u) s 0 a a +
      ((n:ℝ)+1)*M.variation (dVg u) s s + M.mixedVariation (dVg u) s 1 0 s := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  let q := fun i => component Q (e i)
  let k : C(Sphere n, ℝ) := ⟨M.ratio,hu.continuous_ratio hp hg hn⟩
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hx : M.afterShift f := ⟨0,fun i => by simpa using hf i⟩
  have ht' := (hu.trace_limit hp hg hn hx ht (tendsto_const_nhds (x := k*(1+a^2)))).const_mul (-δ)
  have hm {w} (h : w ∈ M.smooth) :
      Tendsto (fun i => M.mixed (dVg u) (f i) w w) atTop
        (𝓝 (M.mixedVariation (dVg u) s 0 w w)) := by
    simpa only [zero_smul,zero_add] using
      M.mixed_limit (dVg u) hl hv hd hb 0 h hx ht (tendsto_const_nhds (x := w))
  have h₁ := (tendsto_finsetSum Finset.univ fun i _ =>
    hm (w := q i) (ho.component_mem _)).sub (hm ho.smooth)
  have h₂ := (M.variation_limit (dVg u) hl hv hd hx ht ht).const_mul ((n:ℝ)+1)
  have h₃ := M.mixed_limit (dVg u) hl hv hd hb 1 (M.smooth_zero hl) hx ht ht
  simp only [one_smul,add_zero] at h₃
  refine le_of_tendsto_of_tendsto ht' ((h₁.add h₂).add h₃) (Eventually.of_forall fun i => ?_)
  simpa [k,q] using ho.smooth_metric e hp hg hn (hf i)

theorem parameter_derivatives (hs : s ∈ closure (hu.model hp hg hn).admissible) :
    let M := hu.model hp hg hn
    let F := cost s a Q (M.B (dVg u))
    ContDiffAt ℝ 2 F 0 ∧
      (∀ v, fderiv ℝ F 0 v = M.variation (dVg u) s (variationMap s a Q v)) ∧
      ∀ v w, fderiv ℝ (fderiv ℝ F) 0 v w =
        M.mixedVariation (dVg u) s (scalar n v) (smoothMap a Q v) (variationMap s a Q w) := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  have hm (v : Parameters n) : smoothMap a Q v ∈ M.smooth :=
    M.add_smooth hl (M.smul_smooth hl ho.smooth v.2.1) (ho.component_mem v.2.2)
  have he := M.parameter_hessian (dVg u) hl hv hd hb (variation_def s a Q) hm
    (r := 0) (by rw [M.translated_zero]; exact hs) 0
  simp only [correctedCost,SmoothShifts.correctedVariation,zero_mul,add_zero,sub_zero] at he
  exact he

end ObserverGeometry
end StrictSupport
end KneserPoulsen
