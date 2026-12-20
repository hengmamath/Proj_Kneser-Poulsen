module

public import KneserPoulsen.SphericalJacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.Connected
public import KneserPoulsen.CapLimits

/-!
# Global inversion of the direction map

The inverse function theorem gives openness. Compactness gives
closedness. Injectivity will come from the supporting-plane property,
so no covering-space argument is needed.
-/

@[expose] public section
noncomputable section
open Set Filter Metric NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace ENNReal

namespace Radial

open Flat

namespace Extension

variable {f : Space (n+1) → Space (n+1)}

theorem local_inverse (h : Extension f) (p : Sphere n) (hd : (fderiv ℝ f p.val).det ≠ 0) :
    ∃ g : Space (n+1) → Space (n+1), ContDiffAt ℝ ∞ g (f p.val) ∧
      ∀ᶠ y in 𝓝 (f p.val), f (g y) = y := by
  let L := (fderiv ℝ f p.val).toContinuousLinearEquivOfDetNeZero hd
  have hL : HasFDerivAt f (L : Space (n+1) →L[ℝ] Space (n+1)) p.val := by
    simpa only [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      (h.diff (ne_zero_of_mem_unit_sphere p)).hasFDerivAt
  have hs := h.smooth p.val (ne_zero_of_mem_unit_sphere p)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨_, hs.to_localInverse hL hn, (hs.hasStrictFDerivAt hL hn).eventually_right_inverse⟩

theorem open_range (h : Extension f) (hd : ∀ p : Sphere n, (fderiv ℝ f p.val).det ≠ 0) :
    IsOpen (range h.sphereMap) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, rfl⟩
  obtain ⟨g,_,hg⟩ := h.local_inverse p (hd p)
  have hc : Tendsto Subtype.val (𝓝 (h.sphereMap p)) (𝓝 (f p.val)) :=
    continuous_subtypeVal.continuousAt
  filter_upwards [hc.eventually hg] with y hy
  have he : ‖g y.val‖ = 1 := by rw [← h.norm, hy, norm_eq_of_mem_sphere]
  exact ⟨⟨g y.val, mem_sphere_zero_iff_norm.mpr he⟩, Subtype.ext hy⟩

theorem onto_sphere (h : Extension f) (hn : 0 < n)
    (hd : ∀ p : Sphere n, (fderiv ℝ f p.val).det ≠ 0) :
    Function.Surjective h.sphereMap := by
  have hr : 1 < Module.rank ℝ (Space (n+1)) :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  have : PreconnectedSpace (Sphere n) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hr _ _)
  have hc : IsClopen (range h.sphereMap) :=
    ⟨(isCompact_range h.sphereMap_continuous).isClosed, h.open_range hd⟩
  rw [← range_eq_univ]
  exact hc.eq_univ ⟨_, mem_range_self (direction 0)⟩

theorem surjective (h : Extension f) (hs : Function.Surjective h.sphereMap) :
    Function.Surjective f := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, h.zero.trans hy.symm⟩
  obtain ⟨x,hx⟩ := hs (direction y)
  have he : f x.val = (direction y).val := congrArg Subtype.val hx
  refine ⟨‖y‖ • x.val, ?_⟩
  rw [h.homogeneous _ (norm_pos_iff.mpr hy), he, direction_val hy, norm_smul_normalize]

theorem injective (h : Extension f) (hs : Function.Injective h.sphereMap) :
    Function.Injective f := by
  intro x y hxy
  have he : ‖x‖ = ‖y‖ := by rw [← h.norm x, hxy, h.norm]
  by_cases hx : x = 0
  · rw [hx, norm_zero] at he
    exact hx.trans (norm_eq_zero.mp he.symm).symm
  have hy : y ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_eq he)
  have hd : direction x = direction y := hs (by rw [h.map_direction hx, h.map_direction hy, hxy])
  have hv := congrArg Subtype.val hd
  rw [direction_val hx, direction_val hy] at hv
  exact (norm_smul_normalize x).symm.trans (by rw [he, hv, norm_smul_normalize])

theorem sphere_bijective (h : Extension f) (hf : Function.Bijective f) :
    Function.Bijective h.sphereMap := by
  refine ⟨fun _ _ he => Subtype.ext (hf.1 (congrArg Subtype.val he)), ?_⟩
  intro p
  obtain ⟨x,hx⟩ := hf.2 p.val
  have hn : ‖x‖ = 1 := by rw [← h.norm, hx, norm_eq_of_mem_sphere]
  exact ⟨⟨x,mem_sphere_zero_iff_norm.mpr hn⟩, Subtype.ext hx⟩

theorem diffeomorphism (h : Extension f) (hf : Function.Bijective f)
    (hd : ∀ p : Sphere n, (fderiv ℝ f p.val).det ≠ 0) :
    SmoothOnSphere h.sphereMap ∧
      ∃ g : Sphere n → Sphere n, SmoothOnSphere g ∧
        Function.LeftInverse g h.sphereMap ∧ Function.RightInverse g h.sphereMap := by
  let e := Equiv.ofBijective h.sphereMap (h.sphere_bijective hf)
  let E := Equiv.ofBijective f hf
  refine ⟨⟨f, fun x => ⟨h.smooth _ (ne_zero_of_mem_unit_sphere x), rfl⟩⟩,
    e.symm, ⟨E.symm, ?_⟩, e.symm_apply_apply, e.apply_symm_apply⟩
  intro p
  have he : f (e.symm p).val = p.val := congrArg Subtype.val (e.apply_symm_apply p)
  have hE (x : Space (n+1)) : f (E.symm x) = x := E.apply_symm_apply x
  refine ⟨?_, hf.1 ((hE _).trans he.symm)⟩
  obtain ⟨g,hg,hh⟩ := h.local_inverse _ (hd (e.symm p))
  rw [he] at hg hh
  exact hg.congr_of_eventuallyEq
    (hh.mono fun y hy => hf.1 ((hE y).trans hy.symm))

end Extension
end Radial
end KneserPoulsen
