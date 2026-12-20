module

public import KneserPoulsen.IdealJacobian

/-!
§3.4. Formula (ideal) and global diffeomorphism

The two equalities for the spatial and time coordinates characterize
the normalized null vector based at the second observer.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Radial

namespace Hyperbolic

variable {x : E}

theorem ideal_normalization (v : E) (hx : ‖x‖ = 1) :
    ‖light v x‖ • ideal v x = light v x := by
  rw [ideal_unit _ hx, norm_smul_normalize]

theorem changeObserver_light (v w : E) (hx : ‖x‖ = 1) :
    denominator v w x • light w (changeObserver v w x) = light v x := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have hp := norm_pos_iff.mpr (light_ne (-w) ((ideal_extension v).ne hn))
  rw [denominator_eq v w hx, mul_comm, mul_smul, changeObserver, Function.comp_apply,
    ← light_homogeneous w _ hp, ideal_normalization _ ((ideal_extension v).norm x |>.trans hx)]
  have he : light w (light (-w) (ideal v x)) = ideal v x := by
    simpa only [neg_neg] using light_inverse (-w) (ideal v x)
  rw [he, ideal_normalization _ hx]

theorem changeObserver_ideal (v w : E) (hx : ‖x‖ = 1) :
    w + boostLinear w (changeObserver v w x) =
      (denominator v w x)⁻¹ • (v + boostLinear v x) ∧
    κ w + ⟪w, changeObserver v w x⟫ = (κ v + ⟪v, x⟫) / denominator v w x := by
  have he := changeObserver_light v w hx
  have ht := congrArg norm he
  have hp := denominator_pos v w hx
  have hn := ((changeObserver_extension v w).norm x).trans hx
  rw [light, hn, one_smul, add_comm _ w, light, hx, one_smul, add_comm _ v] at he
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, light_norm, hn, mul_one, light_norm, hx,
    mul_one] at ht
  refine ⟨?_, (eq_div_iff hp.ne').mpr (by rw [mul_comm]; exact ht)⟩
  rw [← he, inv_smul_smul₀ hp.ne']

end Hyperbolic

namespace StrictSupport

open Hyperbolic

variable [FiniteDimensional ℝ E]

def Ω (u : E → ℝ) (p w : E) : E → E :=
  changeObserver (timeAxis p) w ∘ polarDirection u p

theorem Ω_extension {u : E → ℝ} {p : E} (hu : StrictSupport u) (hg : Separated u p) (w : E) :
    Extension (Ω u p w) :=
  (changeObserver_extension _ w).comp (hu.polarDirection_extension hg)

section

variable {u : Flat.Space (n+1) → ℝ} {p : Flat.Space (n+1)} (hu : StrictSupport u)
    (hg : Separated u p) (w : Flat.Space (n+1))

include hu hg

theorem Ω_bijective (hn : 0 < n) : Function.Bijective (Ω u p w) :=
  (changeObserver_bijective _ w).comp (hu.polarDirection_bijective hg hn)

theorem Ω_det {θ : Flat.Space (n+1)} (hθ : ‖θ‖ = 1) :
    (fderiv ℝ (Ω u p w) θ).det =
      κ (timeAxis p) * (u θ - ⟪p, θ⟫) * (A u θ).det /
        (‖normalRay u p θ‖ ^ (n+1) * denominator (timeAxis p) w (polarDirection u p θ) ^ n) := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have he := hu.polarDirection_extension hg
  rw [Ω, (changeObserver_extension _ w).det_comp he hn,
    changeObserver_det _ _ ((he.norm θ).trans hθ), hu.polarDirection_det hg hθ,
    finrank_euclideanSpace_fin]
  ring

theorem Ω_det_pos {θ : Flat.Space (n+1)} (hθ : ‖θ‖ = 1) :
    0 < (fderiv ℝ (Ω u p w) θ).det := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have he := hu.polarDirection_extension hg
  rw [Ω, (changeObserver_extension _ w).det_comp he hn,
    changeObserver_det _ _ ((he.norm θ).trans hθ)]
  exact mul_pos (one_div_pos.mpr (pow_pos (denominator_pos _ _ ((he.norm θ).trans hθ)) _))
    (hu.polarDirection_det_pos hg hθ)

theorem Ω_diffeomorphism (hn : 0 < n) :
    SmoothOnSphere (hu.Ω_extension hg w).sphereMap ∧
      ∃ g : Sphere n → Sphere n, SmoothOnSphere g ∧
        Function.LeftInverse g (hu.Ω_extension hg w).sphereMap ∧
        Function.RightInverse g (hu.Ω_extension hg w).sphereMap :=
  (hu.Ω_extension hg w).diffeomorphism (hu.Ω_bijective hg w hn)
    (fun θ => (hu.Ω_det_pos hg w (norm_eq_of_mem_sphere θ)).ne')

end
end StrictSupport
end KneserPoulsen
