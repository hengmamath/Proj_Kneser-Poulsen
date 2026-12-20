module

public import KneserPoulsen.ContinuousProjection

/-!
Passage to the limit with moving controls, including singular positive semidefinite matrices.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace FrameSpace

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

variable {ι : Type} {l : Filter ι} {F : FrameSpace u}
  {f : ι → FrameSpace u} {V' : ι → Fin n → Space (n+1)}
  {C' : ι → Matrix (Fin n) (Fin n) ℝ} {a' : ι → ℝ} {q' : ι → Space (n+1)}
  (hu : StrictSupport u) (hn : 2 ≤ n) (hε : 0 ≤ ε)

include hu hn hε

theorem tendsto_threshold (t : ℝ)
    (hf : Tendsto f l (𝓝 F)) (ha : Tendsto a' l (𝓝 a)) (hq : Tendsto q' l (𝓝 q))
    (hC : C ∈ controls n) (hc : Tendsto C' l (𝓝 C)) (hm : ∀ᶠ i in l, C' i ∈ controls n) :
    Tendsto (fun i => (f i).D.threshold ε t (C' i) (a' i) (q' i)) l (𝓝 (F.D.threshold ε t C a q)) := by
  have hb := ((continuous_frame hu).tendsto _).comp hf
  have hg := (((continuous_second hu).matrix_det.tendsto _).comp hf).const_mul (massConstant n)
  have hr := (((hu.radius_continuous.comp continuous_x).tendsto _).comp hf)
  have hx : Tendsto (fun i => (f i).D.sliceFirst (a' i) (q' i)) l (𝓝 (F.D.sliceFirst a q)) :=
    ((continuous_sliceFirst (X := FrameSpace u × ℝ × Space (n+1)) hu
      continuous_fst continuous_snd.fst continuous_snd.snd).tendsto _).comp
        (hf.prodMk_nhds (ha.prodMk_nhds hq))
  have hh := norm_eq_of_mem_sphere F.x
  have hφ := tendsto_φ hn (F.D.frame_unit hu hh) (F.D.factor_pos hu hh hn)
    hε hC hb hg tendsto_const_nhds hx hc (Eventually.of_forall fun i =>
      (f i).D.frame_unit hu (norm_eq_of_mem_sphere _)) hm (Eventually.of_forall fun _ => hε)
  have hoff : Tendsto (fun i => (f i).D.offsetMatrix (a' i) (q' i)) l
      (𝓝 (F.D.offsetMatrix a q)) :=
    ((continuous_offset (X := FrameSpace u × ℝ × Space (n+1)) hu
      continuous_fst continuous_snd.fst continuous_snd.snd).tendsto _).comp
        (hf.prodMk_nhds (ha.prodMk_nhds hq))
  have ht : Tendsto (fun i => (C' i * (f i).D.offsetMatrix (a' i) (q' i)).trace) l
      (𝓝 (C * F.D.offsetMatrix a q).trace) :=
    (continuous_id.matrix_trace.tendsto _).comp (hc.mul hoff)
  have h₀ : Tendsto (fun i => (f i).D.sliceFirst (a' i) (q' i) 0) l
      (𝓝 (F.D.sliceFirst a q 0)) := (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hx
  exact (hr.mul ((hφ.sub_const t).add h₀)).sub ht

omit hn hε in
theorem tendsto_projected (hf : Tendsto f l (𝓝 F)) (hv : Tendsto V' l (𝓝 V)) :
    Tendsto (fun i => (f i).D.projectedControl (V' i)) l (𝓝 (F.D.projectedControl V)) :=
  by
    have h := ((continuous_projectedControl (X := FrameSpace u × (Fin n → Space (n+1)))
      hu continuous_fst continuous_snd).tendsto (F,V)).comp (hf.prodMk_nhds hv)
    simp only [Function.comp_def] at h
    exact h

omit hu hn hε in
theorem tendsto_radialTerm (hf : Tendsto f l (𝓝 F)) (hv : Tendsto V' l (𝓝 V))
    (hq : Tendsto q' l (𝓝 q)) :
    Tendsto (fun i => Frame.radialTerm (f i).x.val (q' i) (V' i)) l
      (𝓝 (Frame.radialTerm F.x.val q V)) := by
  have h := ((continuous_radialTerm (X := FrameSpace u × Space (n+1) × (Fin n → Space (n+1)))
    continuous_fst continuous_snd.fst continuous_snd.snd).tendsto (F,q,V)).comp
    (hf.prodMk_nhds (hq.prodMk_nhds hv))
  simp only [Function.comp_def] at h
  exact h

theorem tendsto_projectedThreshold (t : ℝ) (hf : Tendsto f l (𝓝 F)) (hv : Tendsto V' l (𝓝 V))
    (ha : Tendsto a' l (𝓝 a)) (hq : Tendsto q' l (𝓝 q)) (hp : 0 < (F.D.projectedControl V).trace) :
    Tendsto (fun i => (f i).D.projectedThreshold ε t (V' i) (a' i) (q' i)) l
      (𝓝 (F.D.projectedThreshold ε t V a q)) := by
  have hc := tendsto_projected hu hf hv
  have ht : Tendsto (fun i => ((f i).D.projectedControl (V' i)).trace) l
      (𝓝 (F.D.projectedControl V).trace) := (continuous_id.matrix_trace.tendsto _).comp hc
  have hs := tendsto_threshold hu hn hε t hf ha hq (F.D.normalized_mem hp)
    ((ht.inv₀ hp.ne').smul hc) ((ht.eventually (lt_mem_nhds hp)).mono
      fun i hi => (f i).D.normalized_mem hi)
  exact (ht.mul hs).add (tendsto_radialTerm hf hv hq)

end FrameSpace
end StrictSupport
end KneserPoulsen
