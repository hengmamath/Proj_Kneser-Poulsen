module

public import KneserPoulsen.ParameterHessian

/-!
Signed trace and causal bound after passage to the uniform closure.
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


theorem extended_trace (hs : s ∈ closure (hu.model hp hg hn).admissible)
    (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) :
    let M := hu.model hp hg hn
    let w := fun i => hu.spatialHeight (timeAxis p) (e i)
    (-M.mixedVariation (dVg u) s 0 M.z M.z) +
      (∑ i, M.mixedVariation (dVg u) s 0 (w i) (w i)) +
      M.mixedVariation (dVg u) s 1 0 s = -((n:ℝ)+1)*M.variation (dVg u) s s := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  let w := fun i => hu.spatialHeight (timeAxis p) (e i)
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hx : M.afterShift f := ⟨0,fun i => by simpa using hf i⟩
  have hm {v} (h : v ∈ M.smooth) :
      Tendsto (fun i => M.mixed (dVg u) (f i) v v) atTop
        (𝓝 (M.mixedVariation (dVg u) s 0 v v)) := by
    simpa only [zero_smul,zero_add] using
      M.mixed_limit (dVg u) hl hv hd hb 0 h hx ht (tendsto_const_nhds (x := v))
  have h₁ := (hm M.z_smooth).neg.add
    (tendsto_finsetSum Finset.univ fun i _ => hm (v := w i) (hu.spatialHeight_mem _ _))
  have h₂ := M.mixed_limit (dVg u) hl hv hd hb 1 (M.smooth_zero hl) hx ht ht
  simp only [one_smul,add_zero] at h₂
  have h₃ := (M.variation_limit (dVg u) hl hv hd hx ht ht).const_mul (-((n:ℝ)+1))
  exact tendsto_nhds_unique (h₁.add h₂) (h₃.congr'
    (Eventually.of_forall fun i => (hu.smooth_trace hp hg hn (hf i).1 e).symm))

theorem extended_causal {t : ℝ} (ht : 0 < t) :
    let M := hu.model hp hg hn
    ∃ c D : ℝ, 0 < c ∧ ∀ f ∈ closure M.admissible, ∀ (y : Space (n+1)) (a : ℝ),
      ‖y‖^2 + a^2 ≤ 1 →
      c*M.mass (dVg u) (f + t • M.z) - D*M.mass (dVg u) f ≤
        M.mixedVariation (dVg u) f a (hu.causalHeight (timeAxis p) y) M.z := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  obtain ⟨c,D,hc,he⟩ := hu.smooth_causal hp hg hn ht
  refine ⟨c,D,hc,fun g hg' y a ha => ?_⟩
  obtain ⟨f,hf,hf'⟩ := mem_closure_iff_seq_limit.mp hg'
  have hx : M.afterShift f := ⟨0,fun i => by simpa using hf i⟩
  have hx' : M.afterShift (fun i => f i + t • M.z) :=
    ⟨0,fun i => by simpa using M.shift (hf i) ht.le⟩
  have hm := M.extend_limit hl (M.mass_regular (dVg u) hl hv)
  have h₁ := (hm _ _ hx' (hf'.add_const (t • M.z))).const_mul c
  have h₂ := (hm _ _ hx hf').const_mul D
  have h₃ := M.mixed_limit (dVg u) hl hv hd hb a (w := hu.causalHeight (timeAxis p) y)
    (hu.causalHeight_mem _ _) hx hf' (tendsto_const_nhds (x := M.z))
  refine le_of_tendsto_of_tendsto (h₁.sub h₂) h₃ (Eventually.of_forall fun i => ?_)
  simpa only [add_comm (hu.causalHeight _ _)] using he _ (hf i) y a ha

end StrictSupport
end KneserPoulsen
