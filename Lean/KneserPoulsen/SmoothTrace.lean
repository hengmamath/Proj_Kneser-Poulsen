module

public import KneserPoulsen.KernelDilation

/-!
§8.1. The signed trace identity for the smooth bilinear variation.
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


theorem mixed_integrable (hs : s ∈ heights u) {k : C(Sphere n, ℝ)} (hk : k ∈ heights u)
    (l : C(Sphere n, ℝ)) :
    Integrable (fun x => l x * (hu.model hp hg hn).linearization s k x) (dVg u) :=
  hu.dVg_integrable (l.continuous.mul (hu.model_linearization_continuous hp hg hn hs hk))

theorem smooth_trace (hs : s ∈ heights u)
    (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) :
    let M := hu.model hp hg hn
    let w := fun i => hu.spatialHeight (timeAxis p) (e i)
    (-M.mixed (dVg u) s M.z M.z) + (∑ i, M.mixed (dVg u) s (w i) (w i)) +
      M.mixed (dVg u) s s s = -((n:ℝ)+1)*M.oneForm (dVg u) s s := by
  intro M w
  let F := fun (k : C(Sphere n, ℝ)) (x : Sphere n) => k x * M.linearization s k x
  have hw (i) (_ : i ∈ Finset.univ) : Integrable (F (w i)) (dVg u) :=
    hu.mixed_integrable hp hg hn hs (hu.spatialHeight_mem _ _) _
  have hz : Integrable (F M.z) (dVg u) := hu.mixed_integrable hp hg hn hs M.z_smooth _
  have hs' : Integrable (F s) (dVg u) := hu.mixed_integrable hp hg hn hs hs _
  have hi := integrable_finsetSum _ hw
  have he := integral_congr_ae (μ := dVg u) (Eventually.of_forall fun x =>
    hu.signed_pointwise hp hg hn hs e x)
  change (∫ x, (-F M.z x) + (∑ i, F (w i) x) + F s x ∂dVg u) =
    (∫ x, -((n:ℝ)+1)*s x*M.raw s x ∂dVg u) at he
  rw [integral_add (f := fun x => -F M.z x + ∑ i, F (w i) x) (hz.neg.add hi) hs',
    integral_add (f := fun x => -F M.z x) hz.neg hi,
    integral_neg,integral_finsetSum _ hw] at he
  simp_rw [mul_assoc (-((n:ℝ)+1))] at he
  rw [integral_const_mul] at he
  exact he
end StrictSupport
end KneserPoulsen
