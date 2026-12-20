module

public import KneserPoulsen.UniformHeight
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
§§5 and 8. Compactness for bounded closed families

The proof uses the Euclidean gradient of the homogeneous extension on
a ball avoiding the origin, followed by Arzelà–Ascoli on the sphere.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Metric
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}

theorem height_equicontinuous {A : Set C(Sphere n, ℝ)}
    (ha : A ⊆ closure (hu.model hp hg hn).admissible)
    {M : ℝ} (hb : ∀ s ∈ A, ‖s‖ ≤ M) :
    Equicontinuous (fun s : A => ⇑s.val) := by
  intro x
  have hx := ne_zero_of_mem_unit_sphere x
  have hr := hu.r_pos hx
  have hc : ContinuousAt (fun y : Sphere n => r u y.val) x :=
    (hu.r_smooth hx).continuousAt.comp continuous_subtypeVal.continuousAt
  apply equicontinuousAt_iff_right.mpr
  intro ε hε
  have hsmall : ∀ᶠ y : Sphere n in 𝓝 x,
      M * dist x y + |r u y.val - r u x.val| * M < r u x.val * ε := by
    have ht : ContinuousAt (fun y : Sphere n =>
        M * dist x y + |r u y.val - r u x.val| * M) x :=
      (continuousAt_const.mul (continuousAt_const.dist continuousAt_id)).add
        ((hc.sub continuousAt_const).abs.mul continuousAt_const)
    apply ht.eventually (gt_mem_nhds _)
    simpa only [dist_self, mul_zero, sub_self, abs_zero, zero_mul, add_zero] using mul_pos hr hε
  filter_upwards [hsmall, ball_mem_nhds x one_pos] with y hy hd
  intro f
  have hxy : dist x y < 1 := (dist_comm _ _).trans_lt hd
  have he := (hu.closed_change hp hg hn (ha f.property) hxy).trans
    (mul_le_mul_of_nonneg_right (hb _ f.property) dist_nonneg)
  have hy' : |f.val y| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (f.val.norm_coe_le_norm _).trans (hb _ f.property)
  rw [Real.dist_eq, ← mul_lt_mul_iff_right₀ hr, ← abs_of_pos hr, ← abs_mul,
    abs_of_pos hr]
  refine lt_of_le_of_lt ?_ hy
  rw [show r u x.val * (f.val x - f.val y) =
    r u x.val * f.val x - r u y.val * f.val y + (r u y.val - r u x.val) * f.val y by ring]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hy' (abs_nonneg _)

theorem bounded_compact (M : ℝ) :
    IsCompact (closure (hu.model hp hg hn).admissible ∩ closedBall (0 : C(Sphere n, ℝ)) M) := by
  let A := closure (hu.model hp hg hn).admissible ∩ closedBall (0 : C(Sphere n, ℝ)) M
  have hb : ∀ s ∈ A, ‖s‖ ≤ M := fun _ hs => by
    simpa only [mem_closedBall, dist_zero_right] using hs.2
  have hc : IsClosed A := isClosed_closure.inter isClosed_closedBall
  let e := (ContinuousMap.isometryEquivBoundedOfCompact (Sphere n) ℝ).symm.toHomeomorph
  apply e.isCompact_preimage.mp
  apply BoundedContinuousFunction.arzela_ascoli₂ (closedBall (0:ℝ) M)
    (isCompact_closedBall _ _) _ (hc.preimage e.continuous)
  · intro f x hf
    rw [mem_closedBall, dist_zero_right]
    exact ((e f).norm_coe_le_norm x).trans (hb _ hf)
  · exact (hu.height_equicontinuous hp hg hn inter_subset_left hb).comp
      (fun f : ↥(e ⁻¹' A) => ⟨e f.val, f.property⟩)

theorem closedClass_compact_ball {ε : ℝ} (hε : 0 ≤ ε) (M : ℝ) :
    IsCompact ((hu.model hp hg hn).closedClass ε ∩ closedBall 0 M) := by
  let P := hu.model hp hg hn
  exact (hu.bounded_compact hp hg hn M).of_isClosed_subset
    ((P.closedClass_closed ε).inter isClosed_closedBall)
    (inter_subset_inter (P.closedClass_anti hε) Subset.rfl)

end StrictSupport
end KneserPoulsen
