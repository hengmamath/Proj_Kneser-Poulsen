module

public import KneserPoulsen.LorentzBoost

/-!
§3.4. Injectivity of the polar direction of the unit normal

Two contact points on the same positive ray from p coincide. This is
also true after applying the invertible spatial block of the boost.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial

namespace StrictSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {p θ y : E}

def Separated (u : E → ℝ) (p : E) : Prop :=
  ∀ θ : E, ‖θ‖ = 1 → ⟪p, θ⟫ < u θ

/-- Positive homogeneous extension before the change of frame. -/
def contactRay (u : E → ℝ) (p θ : E) : E := ‖θ‖ • (gradient u θ - p)

def normalRay (u : E → ℝ) (p : E) : E → E :=
  boostLinear (timeAxis p) ∘ contactRay u p

def polarDirection (u : E → ℝ) (p : E) : E → E := rescale (normalRay u p)

theorem normalRay_unit (u : E → ℝ) (p : E) (hθ : ‖θ‖ = 1) :
    normalRay u p θ = boostLinear (timeAxis p) (gradient u θ - p) := by
  simp [normalRay, contactRay, hθ]

theorem polarDirection_unit (u : E → ℝ) (p : E) (hθ : ‖θ‖ = 1) :
    polarDirection u p θ = normalize (normalRay u p θ) := by
  rw [polarDirection, rescale_eq, hθ, one_smul]

variable (hu : StrictSupport u)

include hu

theorem normalRay_homogeneous (p : E) : DegreeOne (normalRay u p) := by
  intro t ht x
  simp only [normalRay, Function.comp_apply, contactRay, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, hu.gradient_zero _ ht, mul_smul, map_smul]

theorem normalRay_smooth (p : E) (hθ : θ ≠ 0) : ContDiffAt ℝ ∞ (normalRay u p) θ :=
  (boostLinear (timeAxis p)).contDiff.contDiffAt.comp θ
    ((contDiffAt_id.norm ℝ hθ).smul ((hu.smooth_gradient hθ).sub contDiffAt_const))

variable (hg : Separated u p)

include hg

theorem contact_ne (hθ : θ ≠ 0) : gradient u θ ≠ p := by
  intro he
  have h := hu.contact (norm_pos_iff.mp (zero_lt_one.trans_eq (norm_normalize hθ).symm))
  rw [NormedSpace.normalize, hu.gradient_zero _ (inv_pos.mpr (norm_pos_iff.mpr hθ)), he] at h
  exact (hg _ (norm_normalize hθ)).ne h

theorem normalRay_ne (hθ : θ ≠ 0) : normalRay u p θ ≠ 0 := by
  intro he
  have hz := boostLinear_injective (timeAxis p) (he.trans (map_zero _).symm :
    boostLinear (timeAxis p) (contactRay u p θ) = boostLinear (timeAxis p) 0)
  exact smul_ne_zero (norm_ne_zero_iff.mpr hθ) (sub_ne_zero.mpr (hu.contact_ne hg hθ)) hz

theorem polarDirection_extension : Extension (polarDirection u p) :=
  rescale_extension (hu.normalRay_homogeneous p) (fun _ h => hu.normalRay_smooth p h)
    (fun _ h => hu.normalRay_ne hg h)

theorem ray_unique (hθ : ‖θ‖ = 1) (hy : ‖y‖ = 1) {r s : ℝ} (hr : 0 < r) (hs : r ≤ s)
    (he : s • (gradient u θ - p) = r • (gradient u y - p)) : θ = y := by
  by_contra hn
  have h := congrArg (fun x : E => ⟪x, θ⟫) he
  rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left,
    hu.contact (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm))] at h
  have hl := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr (hg θ hθ).le)
  have ht := mul_lt_mul_of_pos_left (sub_lt_sub_right (hu.support_gap hy hθ (Ne.symm hn)) ⟪p, θ⟫) hr
  exact (not_lt_of_ge (hl.trans_eq h)) ht

theorem polarDirection_injective_unit (hθ : ‖θ‖ = 1) (hy : ‖y‖ = 1) (he : polarDirection u p θ = polarDirection u p y) : θ = y := by
  rw [polarDirection_unit _ _ hθ, polarDirection_unit _ _ hy] at he
  have h : ‖normalRay u p y‖ • normalRay u p θ = ‖normalRay u p θ‖ • normalRay u p y := by
    calc
      _ = ‖normalRay u p y‖ • (‖normalRay u p θ‖ • normalize (normalRay u p θ)) := by
        rw [norm_smul_normalize]
      _ = _ := by rw [he, smul_comm, norm_smul_normalize]
  have heq : ‖normalRay u p y‖ • (gradient u θ - p) =
      ‖normalRay u p θ‖ • (gradient u y - p) := by
    apply boostLinear_injective (timeAxis p)
    rw [map_smul, map_smul, ← normalRay_unit _ _ hθ, ← normalRay_unit _ _ hy]
    exact h
  rcases le_total ‖normalRay u p θ‖ ‖normalRay u p y‖ with hl | hl
  · exact hu.ray_unique hg hθ hy
      (norm_pos_iff.mpr (hu.normalRay_ne hg (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)))) hl heq
  exact (hu.ray_unique hg hy hθ
    (norm_pos_iff.mpr (hu.normalRay_ne hg (norm_pos_iff.mp (zero_lt_one.trans_eq hy.symm)))) hl heq.symm).symm

end StrictSupport
end KneserPoulsen
