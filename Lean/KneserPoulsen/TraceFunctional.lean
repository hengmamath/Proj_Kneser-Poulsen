module

public import KneserPoulsen.NormalTrace

/-!
Weak limits of trace densities tested against moving continuous weights.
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



def traceIntegral (s k : C(Sphere n, ℝ)) :=
  let M := hu.model hp hg hn
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  ∑ i, M.mixedVariation (dVg u) s 0 (hu.normalDirection e i) (k * hu.normalCoefficient e i)

theorem trace_limit {f g : ℕ → C(Sphere n, ℝ)} {k : C(Sphere n, ℝ)}
    (hf : (hu.model hp hg hn).afterShift f) (ht : Tendsto f atTop (𝓝 s))
    (hg' : Tendsto g atTop (𝓝 k)) :
    let M := hu.model hp hg hn
    Tendsto (fun i => ∫ x, g i x * M.traceDensity (f i) x ∂dVg u) atTop
      (𝓝 (hu.traceIntegral hp hg hn s k)) := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have hv := hu.lineVariation hp hg hn
  have hb := hu.model_firstBound hp hg hn
  have hd : Dense M.smooth := hu.dense_heights
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have he (i : Fin (n+2)) := M.mixed_limit (dVg u) hl hv hd hb 0
    (hu.normalDirection_mem e i) hf ht (hg'.mul_const (hu.normalCoefficient e i))
  have hh := tendsto_finsetSum Finset.univ (fun i _ => he i)
  simp only [zero_smul,zero_add] at hh
  obtain ⟨r,hr⟩ := hf
  exact hh.congr' (Eventually.of_forall fun i =>
    (hu.integral_trace_expansion hp hg hn (M.smooth_of_shift hl (hr i)) (g i) e).symm)

theorem trace_smooth (hs : s ∈ heights u) (k : C(Sphere n, ℝ)) :
    let M := hu.model hp hg hn
    hu.traceIntegral hp hg hn s k = ∫ x, k x * M.traceDensity s x ∂dVg u := by
  let M := hu.model hp hg hn
  obtain ⟨r,_,hr⟩ := M.smooth_eventually_admissible (hu.model_linear hp hg hn) hs
  exact tendsto_nhds_unique (hu.trace_limit hp hg hn (f := fun _ => s)
    ⟨r,fun _ => hr⟩ tendsto_const_nhds (tendsto_const_nhds (x := k))) tendsto_const_nhds

theorem trace_integrable (hs : s ∈ heights u) (k : C(Sphere n, ℝ)) :
    Integrable (fun x => k x * (hu.model hp hg hn).traceDensity s x) (dVg u) :=
  hu.dVg_integrable (k.continuous.mul (hu.model_trace_continuous hp hg hn hs))

theorem trace_measure (hs : s ∈ closure (hu.model hp hg hn).admissible) :
    ∃ μ : Measure (Sphere n), IsFiniteMeasure μ ∧ ∀ k : C(Sphere n, ℝ),
      hu.traceIntegral hp hg hn s k = ∫ x, k x ∂μ := by
  let M := hu.model hp hg hn
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hx : M.afterShift f := ⟨0,fun i => by simpa using hf i⟩
  have he (k : C(Sphere n, ℝ)) := hu.trace_limit hp hg hn hx ht (tendsto_const_nhds (x := k))
  have hi (i : ℕ) := hu.trace_integrable hp hg hn (hf i).1
  let L : C(Sphere n, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := hu.traceIntegral hp hg hn s
      map_add' := fun k l => by
        refine tendsto_nhds_unique (he (k+l)) (((he k).add (he l)).congr'
          (Eventually.of_forall fun i => ?_))
        simp only [_root_.add_apply,add_mul,integral_add (hi i k) (hi i l)]
      map_smul' := fun a k => by
        refine tendsto_nhds_unique (he (a • k)) (((he k).const_mul a).congr'
          (Eventually.of_forall fun i => ?_))
        simp only [_root_.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul] }
  apply measure_of_positive_linear L
  intro k hk
  exact ge_of_tendsto (he k) (Eventually.of_forall fun i => integral_nonneg fun x =>
    mul_nonneg (hk x) (jetTrace_pos hn (M.factor x) ((hf i).2 x)).le)

end StrictSupport
end KneserPoulsen
