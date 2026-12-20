module

public import KneserPoulsen.TestLinearity

/-!
§§8.1 and 9.2. The diagonal of the translation kernel.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open scoped Matrix.Norms.L2Operator
open Garding

variable (hu : StrictSupport u)

def spatialHeight (c y : Space (n+1)) :=
  hu.translation (boostLinear c y) ⟪c,y⟫

theorem spatialHeight_mem (c y : Space (n+1)) : hu.spatialHeight c y ∈ heights u :=
  hu.translation_mem _ _

theorem spatialHeight_apply (c y : Space (n+1)) (x : Sphere n) :
    hu.spatialHeight c y x = -⟪y,rest c (b u x.val) (u x.val / r u x.val)⟫ := by
  rw [spatialHeight,hu.translation_apply,boostLinear_symmetric,rest,inner_sub_right,
    real_inner_smul_right,real_inner_comm y c]
  ring

theorem time_height (c : Space (n+1)) (x : Sphere n) :
    hu.ambientHeight c x = time c (b u x.val) (u x.val / r u x.val) := by
  rw [← hu.translation_observer,hu.translation_apply,time]

theorem causalHeight_eq (c y : Space (n+1)) :
    hu.causalHeight c y = hu.ambientHeight c + hu.spatialHeight c y := by
  ext x
  rw [causalHeight,hu.translation_apply,_root_.add_apply,← hu.translation_observer,
    hu.translation_apply,spatialHeight,hu.translation_apply,rest,time,boostLinear_neg,
    inner_sub_left,κ, norm_neg,inner_neg_left,real_inner_smul_left,inner_neg_left,κ]
  ring

def translationKernel (x : Sphere n) :=
  hu.translation (-(b u x.val)) (-(u x.val / r u x.val))

theorem kernel_mem (x : Sphere n) : hu.translationKernel x ∈ heights u := hu.translation_mem _ _

theorem kernel_apply (x y : Sphere n) :
    hu.translationKernel x y = ⟪b u x.val,b u y.val⟫ -
      (u x.val / r u x.val)*(u y.val / r u y.val) := by
  rw [translationKernel,hu.translation_apply,inner_neg_left]
  ring

theorem translation_kernel (c : Space (n+1))
    (e : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))) (x : Sphere n) :
    hu.translationKernel x =
      -(hu.ambientHeight c x) • hu.ambientHeight c +
        ∑ i, (hu.spatialHeight c (e i) x) • hu.spatialHeight c (e i) := by
  ext y
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul,hu.spatialHeight_apply,neg_mul_neg,hu.time_height,hu.kernel_apply]
  simp_rw [real_inner_comm (rest c (b u x.val) (u x.val / r u x.val)) _]
  rw [e.sum_inner_mul_inner,rest_inner]
  ring

theorem kernel_first (x : Sphere n) (D : Frame u x.val) :
    (D.jet (extension u (hu.translationKernel x))).1 = EuclideanSpace.single 0 1 := by
  rw [translationKernel,hu.translation_normal_first,rest,map_neg (boostLinear _),neg_smul,neg_sub_neg,
    neg_sub]
  change D.basis.repr (axis u x.val) = _
  rw [← D.first_vector,D.basis.repr_self]

theorem kernel_matrix (x : Sphere n) (D : Frame u x.val) :
    jetMatrix D.frame (D.jet (extension u (hu.translationKernel x))) = 0 := by
  have he := hu.b_orthogonal (ne_zero_of_mem_unit_sphere x)
  rw [time] at he
  rw [translationKernel,hu.translation_normal_matrix,time,inner_neg_right,mul_neg,neg_sub_neg,← neg_sub,he,
    neg_zero,zero_smul]
end StrictSupport
end KneserPoulsen
