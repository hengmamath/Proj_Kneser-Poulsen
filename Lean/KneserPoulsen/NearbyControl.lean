module

public import KneserPoulsen.ThresholdLimit

/-!
A small loss in the target constraint covers all changes of the normalized source control.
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

variable {a t₀ t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

variable {ι : Type} {l : Filter ι} {F : FrameSpace u}
  {f : ι → FrameSpace u} {V' : ι → Fin n → Space (n+1)}
  {C' : ι → Matrix (Fin n) (Fin n) ℝ} {a' : ι → ℝ} {q' : ι → Space (n+1)}
  (hu : StrictSupport u) (hn : 2 ≤ n) (hε : 0 ≤ ε)

def compares (F : FrameSpace u) (ε t₀ t ρ : ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (a : ℝ)
    (q x : Space (n+1)) : Prop :=
  let V := F.D.controlVectors (CFC.sqrt C)
  ∃ D : Frame u (direction x).val, 0 < (D.projectedControl V).trace ∧
    F.D.threshold ε t C (a/ρ^2) (ρ⁻¹ • q) ≤
      D.projectedThreshold ε t₀ V (a/‖x‖^2) (‖x‖⁻¹ • q)

theorem compares_lower {x : Space (n+1)} (hc : F.compares ε t₀ t ρ C a q x)
    (hu : StrictSupport u) (hn : 2 ≤ n) (hε : 0 ≤ ε)
    (hx : x ≠ 0) (hr : Z x = q) (hz : ∀ v w, ⟪Z v,w⟫ = ⟪Z w,v⟫)
    (ha : ∀ D : Frame u (direction x).val, relaxJet (D.sliceJet (a/‖x‖^2) (‖x‖⁻¹ • q) Z) t₀ ∈
      admissibleJets D.frame (massConstant n * D.second.det) ε) :
    F.D.threshold ε t C (a/ρ^2) (ρ⁻¹ • q) ≤
      ∑ i, ⟪Z (F.D.controlVectors (CFC.sqrt C) i),F.D.controlVectors (CFC.sqrt C) i⟫ := by
  obtain ⟨D,hp,h⟩ := hc
  have hr' : Z (direction x).val = ‖x‖⁻¹ • q := by
    rw [direction_val hx,NormedSpace.normalize,map_smul,hr]
  exact h.trans (D.projected_lower hu (norm_eq_of_mem_sphere _) hn hε hp hr' hz (ha D))

include hu

theorem tendsto_vectors (hf : Tendsto f l (𝓝 F)) (hC : C ∈ controls n)
    (hc : Tendsto C' l (𝓝 C)) (hm : ∀ᶠ i in l, C' i ∈ controls n) :
    Tendsto (fun i => (f i).D.controlVectors (CFC.sqrt (C' i))) l
      (𝓝 (F.D.controlVectors (CFC.sqrt C))) := by
  have hs : Tendsto (fun i => CFC.sqrt (C' i)) l (𝓝 (CFC.sqrt C)) :=
    (CFC.continuousOn_sqrt C hC.1.nonneg).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hc,hm.mono fun i hi => hi.1.nonneg⟩)
  have h := ((continuous_controlVectors (X := FrameSpace u × Matrix (Fin n) (Fin n) ℝ) hu
    continuous_fst continuous_snd).tendsto _).comp (hf.prodMk_nhds hs)
  simp only [Function.comp_def] at h
  exact h

include hn hε in
theorem compare_near {x' : ι → Space (n+1)} (ht : t₀ < t) (hρ : 0 < ρ)
    (hf : Tendsto f l (𝓝 F)) (ha : Tendsto a' l (𝓝 a)) (hq : Tendsto q' l (𝓝 q))
    (hC : C ∈ controls n) (hc : Tendsto C' l (𝓝 C)) (hm : ∀ᶠ i in l, C' i ∈ controls n)
    (hx : Tendsto x' l (𝓝 (ρ • F.x.val))) :
    ∀ᶠ i in l, (f i).compares ε t₀ t ρ (C' i) (a' i) (q' i) (x' i) := by
  have hh := norm_eq_of_mem_sphere F.x
  have h₀ := ne_zero_of_mem_unit_sphere F.x
  have h₁ := smul_ne_zero hρ.ne' h₀
  have hd : Tendsto (fun i => direction (x' i)) l (𝓝 F.x) := by
    have he : direction (ρ • F.x.val) = F.x := Subtype.ext (by
      rw [direction_val h₁,normalize_smul_of_pos hρ,normalize_eq_self_of_norm_eq_one hh])
    rw [← he]
    exact (direction_continuousAt h₁).tendsto.comp hx
  have hx' : Tendsto (fun i => ‖x' i‖) l (𝓝 ρ) := by
    simpa only [norm_smul,Real.norm_of_nonneg hρ.le,hh,mul_one] using hx.norm
  have hv := tendsto_vectors hu hf hC hc hm
  have hb := (nearby_tendsto hu F).comp hd
  have he : (F.D.projectedControl (F.D.controlVectors (CFC.sqrt C))).trace = 1 := by
    rw [F.D.projected_control_eq hu hh hC,hC.2]
  have hp := zero_lt_one.trans_eq he.symm
  have htrace := (continuous_id.matrix_trace.tendsto _).comp (tendsto_projected hu hb hv)
  have hnew := tendsto_projectedThreshold hu hn hε t₀ hb hv
    (ha.div (hx'.pow 2) (pow_ne_zero _ hρ.ne')) ((hx'.inv₀ hρ.ne').smul hq) hp
  rw [F.D.projected_threshold_eq hu hh hC] at hnew
  have hold := tendsto_threshold hu hn hε t hf (ha.div_const (ρ^2))
    ((tendsto_const_nhds (x := ρ⁻¹)).smul hq) hC hc hm
  filter_upwards [htrace.eventually (lt_mem_nhds hp),hold.eventually_lt hnew
    (F.D.threshold_pos_loss (hu.r_pos h₀) ht _ _ _)] with i hi hi'
  exact ⟨(nearby hu F (direction (x' i))).D,hi,hi'.le⟩

end FrameSpace
end StrictSupport
end KneserPoulsen
