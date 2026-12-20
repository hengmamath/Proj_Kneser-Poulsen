module

public import KneserPoulsen.StrictApproximation

/-!
§6.3. Positive variation, strict approximation and strict order for the support geometry.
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


theorem model_frame_unit (x : Sphere n) : IsUnit ((hu.model hp hg hn).frame x) :=
  (hu.basisAt x).frame_unit hu (norm_eq_of_mem_sphere x)

theorem strict_approximation {ε : ℝ} (hε : 0 ≤ ε) (he : ε < (hu.model hp hg hn).minDensity
    (hu.model hp hg hn).z) (hs : s ∈ (hu.model hp hg hn).closedClass ε) :
    let M := hu.model hp hg hn
    ∃ f : ℕ → C(Sphere n, ℝ), (∀ i, f i ∈ M.strictClass ε) ∧ Tendsto f atTop (𝓝 s) ∧
      Tendsto (fun i => M.smoothCost (dVg u) (f i)) atTop (𝓝 (M.B (dVg u) s)) ∧
      ∀ k : C(Sphere n, ℝ), Tendsto (fun i => M.oneForm (dVg u) (f i) k) atTop
        (𝓝 (M.variation (dVg u) s k)) := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have h := hu.lineVariation hp hg hn
  rw [← M.closure_strictClass hl (hu.model_frame_unit hp hg hn) hε he] at hs
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hs
  have hf' (i) : f i ∈ M.admissible := M.smoothClass_anti hε (M.strictClass_subset _ (hf i))
  exact ⟨f,hf,ht,M.extend_tendsto hl (M.cost_regular (dVg u) hl h) hf' ht,
    fun k => M.extend_tendsto hl (M.variation_regular_all (dVg u) hl h hu.dense_heights k) hf' ht⟩

theorem residual {ε : ℝ} (hε : 0 ≤ ε) (hs : s ∈ (hu.model hp hg hn).closedClass ε) :
    let M := hu.model hp hg hn
    0 ≤ M.B (dVg u) s ∧ ∃ μ : Measure (Sphere n), IsFiniteMeasure μ ∧
      M.mass (dVg u) s = ε * (∫ x, M.z x ∂dVg u) + (∫ x, M.z x ∂μ) ∧
      ∀ k : C(Sphere n, ℝ), M.variation (dVg u) s k =
        ε * (∫ x, k x ∂dVg u) + (∫ x, k x ∂μ) := by
  let := hu.volume_finite
  let M := hu.model hp hg hn
  have hl := hu.model_linear hp hg hn
  have h := hu.lineVariation hp hg hn
  exact ⟨M.B_nonnegative (dVg u) hl h (M.closedClass_anti hε hs),
    M.residual_mass (dVg u) hl h hu.dense_heights hε hs⟩

theorem strict_order {ε : ℝ} {w : C(Sphere n, ℝ)} (hε : 0 ≤ ε)
    (hs : s ∈ (hu.model hp hg hn).closedClass ε) (hw : w ∈ (hu.model hp hg hn).closedClass ε)
    (hle : s ≤ w) (hne : s ≠ w) :
    let M := hu.model hp hg hn
    M.B (dVg u) w + ε * (∫ x, w x ∂dVg u) < M.B (dVg u) s + ε * (∫ x, s x ∂dVg u) := by
  let := hu.volume_finite
  let := hu.volume_full
  exact (hu.model hp hg hn).strict_order (dVg u) (hu.model_linear hp hg hn)
    (hu.lineVariation hp hg hn) hu.dense_heights (hu.model_firstBound hp hg hn) hε hs hw hle hne
end StrictSupport
end KneserPoulsen
