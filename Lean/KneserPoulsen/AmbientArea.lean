module

public import KneserPoulsen.SmoothGeometry

/-!
§3.4. Lemma 3.2 for the support functions used in the reduction

The integral in B is in the order of the manuscript. The local identity
is given both pointwise and on arbitrary measurable subsets.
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

theorem ambient_cost (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
    (w : Space (n+1)) :
    (hu.model hp hg hn).smoothCost (dVg u) (hu.ambientHeight w) = 1 :=
  (hu.model_cost_integrable hp hg hn (hu.ambient_mem w)).2.2.trans
    (hu.primitive_total hp hg w (by omega))

end StrictSupport

open StrictSupport

variable {u : Space (n+1) → ℝ} {p : Space (n+1)}

theorem lemma_3_2 (hn : 2 ≤ n) (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p)
    (w : Space (n+1)) :
    let Ωw := (hu.Ω_extension hg w).sphereMap
    SmoothOnSphere Ωw ∧
    (∃ g : Sphere n → Sphere n, SmoothOnSphere g ∧
      Function.LeftInverse g Ωw ∧ Function.RightInverse g Ωw) ∧
    (∀ x : Sphere n, hu.primitive p (hu.ambientHeight w) x =
      areaDensity u p w x / (area n).real univ) ∧
    (∀ s : Set (Sphere n), MeasurableSet s →
      (∫ x in s, hu.primitive p (hu.ambientHeight w) x ∂dVg u) =
        (area n).real (Ωw '' s) / (area n).real univ) ∧
    (∫ t in Ioi (0 : ℝ), ∫ x : Sphere n, z u (timeAxis p) x.val *
      hu.density (hu.ambientHeight w + t • hu.ambientHeight (timeAxis p)) x ∂dVg u) = 1 := by
  have h : 0 < n := by omega
  obtain ⟨hs,hi⟩ := hu.Ω_diffeomorphism hg w h
  exact ⟨hs, hi, hu.primitive_eq hp hg w h, fun _ => hu.primitive_area hp hg w h,
    hu.ambient_cost hp hg hn w⟩

theorem SupportGap.eventually_separated (hu : RegularSupport u) (h : SupportGap n u) :
    ∃ p : Space (n+1), ‖p‖ < 1 ∧ ∀ᶠ k in atTop,
      Separated (fun x => Lift.u k (u x)) p := by
  obtain ⟨p,hp,r,hr,hg⟩ := h.shrink hu
  refine ⟨p,hp,?_⟩
  filter_upwards [hg] with k hk
  intro θ hθ
  exact (lt_add_of_pos_right _ hr).trans_le (hk ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩)

theorem RegularSupport.ambient_cost (hn : 2 ≤ n) (hu : RegularSupport u) (h : SupportGap n u) :
    ∃ p : Space (n+1), ‖p‖ < 1 ∧ ∀ᶠ k in atTop, ∀ w : Space (n+1),
      (∫ t in Ioi (0 : ℝ), ∫ x : Sphere n,
        z (fun y => Lift.u k (u y)) (timeAxis p) x.val *
          (hu.strict k).density ((hu.strict k).ambientHeight w +
            t • (hu.strict k).ambientHeight (timeAxis p)) x
        ∂dVg (fun y => Lift.u k (u y))) = 1 := by
  obtain ⟨p,hp,hg⟩ := h.eventually_separated hu
  refine ⟨p,hp,?_⟩
  filter_upwards [hg] with k hk
  exact fun w => (hu.strict k).ambient_cost hp hk hn w

end KneserPoulsen
