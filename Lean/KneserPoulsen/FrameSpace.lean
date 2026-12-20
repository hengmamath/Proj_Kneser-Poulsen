module

public import KneserPoulsen.LocalPrimitive

/-!
§3.2. Compactness of the space of pointwise frames

The frames need not have a continuous global section. We retain all
orthonormal bases with the correct first column and pass continuous
scalar invariants down to the sphere.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

theorem normal_continuous (hu : StrictSupport u) :
    Continuous (fun x : Sphere n => N u x.val) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hu.N_smooth (ne_zero_of_mem_unit_sphere x)).continuousAt.comp continuous_subtypeVal.continuousAt

theorem plane_continuous (hu : StrictSupport u) :
    Continuous (fun x : Sphere n => b u x.val) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hu.b_smooth (ne_zero_of_mem_unit_sphere x)).continuousAt.comp continuous_subtypeVal.continuousAt

theorem radius_continuous (hu : StrictSupport u) :
    Continuous (fun x : Sphere n => r u x.val) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hu.r_smooth (ne_zero_of_mem_unit_sphere x)).continuousAt.comp continuous_subtypeVal.continuousAt

theorem depth_continuous (hu : StrictSupport u) :
    Continuous (fun x : Sphere n => Real.sqrt (R u x.val)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hu.sqrtR_smooth (ne_zero_of_mem_unit_sphere x)).continuousAt.comp
      continuous_subtypeVal.continuousAt

theorem boost_continuous {Y : Type} [TopologicalSpace Y] {v x : Y → Space (n+1)}
    (hv : Continuous v) (hx : Continuous x) : Continuous (fun y => boostLinear (v y) (x y)) := by
  simp only [boostLinear_apply, boost]
  exact hx.add (((hv.inner hx).div ((continuous_κ.comp hv).add continuous_const)
    (fun y => (show 0 < κ (v y) + 1 by linarith [κ_pos (v y)]).ne')).smul hv)

theorem axis_continuous (hu : StrictSupport u) : Continuous (fun x : Sphere n => axis u x.val) := by
  have ht : Continuous (fun x : Sphere n => u x.val / r u x.val) := by
    simp_rw [← z_origin]
    exact (hu.ambientHeight 0).continuous
  exact (boost_continuous hu.normal_continuous hu.plane_continuous).sub
    (ht.smul hu.normal_continuous)

structure FrameSpace (u : Space (n+1) → ℝ) where
  x : Sphere n
  D : Frame u x.val

namespace FrameSpace

def embed (a : FrameSpace u) : Sphere n × (Fin (n+1) → Sphere n) :=
  (a.x, fun i => ⟨a.D.basis i, mem_sphere_zero_iff_norm.mpr (a.D.basis.orthonormal.1 i)⟩)

instance : TopologicalSpace (FrameSpace u) := TopologicalSpace.induced embed inferInstance

theorem inducing : Topology.IsInducing (embed (u := u)) := ⟨rfl⟩

theorem continuous_x : Continuous (x (u := u)) := inducing.continuous.fst

theorem continuous_basis (i : Fin (n+1)) :
    Continuous (fun a : FrameSpace u => a.D.basis i) :=
  continuous_subtypeVal.comp ((continuous_apply i).comp inducing.continuous.snd)

theorem range_embed (u : Space (n+1) → ℝ) :
    range (embed (u := u)) = {a : Sphere n × (Fin (n+1) → Sphere n) |
      Orthonormal ℝ (fun i => (a.2 i).val) ∧ (a.2 0).val = axis u a.1.val} := by
  ext a
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.D.basis.orthonormal, b.D.first_vector⟩
  · rintro ⟨h,h₀⟩
    have ht := h.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    let B := OrthonormalBasis.mk h ht.ge
    have he : ∀ i, B i = (a.2 i).val := fun i => congrFun (OrthonormalBasis.coe_mk h ht.ge) i
    exact ⟨⟨a.1, ⟨B, (he 0).trans h₀⟩⟩, Prod.ext rfl (funext fun i => Subtype.ext (he i))⟩

theorem compact (hu : StrictSupport u) : CompactSpace (FrameSpace u) := by
  constructor
  rw [inducing.isCompact_iff, image_univ, range_embed]
  apply IsClosed.isCompact
  rw [Set.ofPred_and]
  have hv (i : Fin (n+1)) :
      Continuous (fun a : Sphere n × (Fin (n+1) → Sphere n) => (a.2 i).val) :=
    continuous_subtypeVal.comp ((continuous_apply i).comp continuous_snd)
  apply IsClosed.inter _ (isClosed_eq (hv 0) (hu.axis_continuous.comp continuous_fst))
  simp only [orthonormal_iff_ite, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((hv i).inner (hv j)) continuous_const

theorem quotient (hu : StrictSupport u) : Topology.IsQuotientMap (x (u := u)) := by
  let := compact hu
  exact continuous_x.isClosedMap.isQuotientMap continuous_x
    (fun y => ⟨⟨y, hu.basisAt y⟩, rfl⟩)

end FrameSpace
end StrictSupport
end KneserPoulsen
