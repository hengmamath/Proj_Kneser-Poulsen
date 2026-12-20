module

public import KneserPoulsen.MetricMatrix

/-!
Pointwise metric bound and the cancellation of the base kernel with the scaling derivative.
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

theorem pointwise (hs : s ∈ (hu.model hp hg hn).admissible) (x : Sphere n) :
    let M := hu.model hp hg hn
    let q := fun i => component Q (e i)
    (-(δ*(M.ratio x*(1+a x^2))))*M.traceDensity s x ≤
      (∑ i, q i x * M.linearization s (q i) x) - a x * M.linearization s a x +
      ((n:ℝ)+1)*(s x * M.raw s x) + s x * M.linearization s s x := by
  intro M q
  let D := hu.basisAt x
  have hm := D.matrix_lower hu (norm_eq_of_mem_sphere x) (ho.kernel_mem e hp hg hn x)
    (fun _ hv => ho.kernel_metric e hp hg hn x hv)
  have hf : (M.jet (kernel e a Q x) x).1 = (M.jet (hu.translationKernel x) x).1 :=
    (ho.kernel_first e hp hg hn x D).trans (hu.kernel_first x D).symm
  have he : -(δ*M.ratio x*(1+a x^2))*M.traceDensity s x ≤
      M.linearization s (kernel e a Q x) x - M.linearization s (hu.translationKernel x) x :=
    jet_metric_lower (M.factor x) (hs.2 x) hf (hu.kernel_matrix x D) hm
  obtain ⟨F,hF⟩ := M.linearization_agree (hu.model_linear hp hg hn) s x
  have hq (i) : F (q i) = M.linearization s (q i) x := hF _ (ho.component_mem _)
  have hk : M.linearization s (kernel e a Q x) x =
      -(a x * M.linearization s a x) + ∑ i, q i x * M.linearization s (q i) x := by
    rw [← hF _ (ho.kernel_mem e hp hg hn x)]
    change F (-(a x) • a + ∑ i, (q i x) • q i) = _
    simp only [map_add,map_sum,map_smul,smul_eq_mul,neg_mul,hF _ ho.smooth,hq]
  have hl := hu.scaling_kernel hp hg hn hs.1 x
  dsimp only at hl
  rw [M.linearization_line (hu.model_linear hp hg hn) (hu.kernel_mem x) hs.1] at hl
  rw [hk] at he
  linarith

theorem smooth_metric (hs : s ∈ (hu.model hp hg hn).admissible) :
    let M := hu.model hp hg hn
    let q := fun i => component Q (e i)
    (-δ)*(∫ x, M.ratio x*(1+a x^2)*M.traceDensity s x ∂dVg u) ≤
      (∑ i, M.mixed (dVg u) s (q i) (q i)) - M.mixed (dVg u) s a a +
      ((n:ℝ)+1)*M.oneForm (dVg u) s s + M.mixed (dVg u) s s s := by
  intro M q
  let F := fun (k : C(Sphere n, ℝ)) (x : Sphere n) => k x * M.linearization s k x
  have hq (i) (_ : i ∈ Finset.univ) : Integrable (F (q i)) (dVg u) :=
    hu.mixed_integrable hp hg hn hs.1 (ho.component_mem _) _
  have ha : Integrable (F a) (dVg u) := hu.mixed_integrable hp hg hn hs.1 ho.smooth _
  have hw : Integrable (F s) (dVg u) := hu.mixed_integrable hp hg hn hs.1 hs.1 _
  have ht : Integrable (fun x => M.ratio x * (1 + a x^2) * M.traceDensity s x) (dVg u) :=
    hu.dVg_integrable (((hu.continuous_ratio hp hg hn).mul
    (continuous_const.add (a.continuous.pow 2))).mul (hu.model_trace_continuous hp hg hn hs.1))
  let := hu.volume_finite
  have hi := M.test_integrable (dVg u) hs.1 s
  have hg' : Integrable (fun x => (∑ i, F (q i) x) - F a x) (dVg u) :=
    (integrable_finsetSum _ hq).sub ha
  have hb : Integrable (fun x => ((n:ℝ)+1)*(s x*M.raw s x)) (dVg u) := hi.const_mul _
  have h₁ : Integrable (fun x => (∑ i, F (q i) x) - F a x +
      ((n:ℝ)+1)*(s x*M.raw s x)) (dVg u) := hg'.add hb
  have he := integral_mono (ht.const_mul (-δ)) (show Integrable (fun x =>
      (∑ i, F (q i) x) - F a x + ((n:ℝ)+1)*(s x*M.raw s x) + F s x) (dVg u) from h₁.add hw)
    (fun x => by simpa only [neg_mul,mul_assoc] using ho.pointwise e hp hg hn hs x)
  rw [integral_add h₁ hw,integral_add hg' hb,integral_sub (integrable_finsetSum _ hq) ha,
    integral_finsetSum _ hq,integral_const_mul,integral_const_mul] at he
  exact he

end ObserverGeometry
end StrictSupport
end KneserPoulsen
