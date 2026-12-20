module

public import KneserPoulsen.ObserverTrace

/-!
First and second derivatives of a centered square on the support sphere.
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

variable (hu : StrictSupport u) {s : C(Sphere n, ℝ)}

def halfSquare (a t : ℝ) := (t-a)^2/2

theorem halfSquare_deriv (a : ℝ) :
    deriv (halfSquare a) = fun t => t-a := by
  funext t
  have h := (((hasDerivAt_id' t).sub_const a).pow 2).div_const 2
  have he : HasDerivAt (halfSquare a) (t-a) t := by
    unfold halfSquare
    convert h using 1
    norm_num
  exact he.deriv

theorem halfSquare_deriv_two (a t : ℝ) : deriv (deriv (halfSquare a)) t = 1 := by
  rw [halfSquare_deriv]
  exact ((hasDerivAt_id' t).sub_const a).deriv

theorem halfSquare_smooth (a : ℝ) : ContDiff ℝ ∞ (halfSquare a) := by
  unfold halfSquare
  fun_prop

def centeredSquare (s : C(Sphere n, ℝ)) (x : Sphere n) : C(Sphere n, ℝ) :=
  ⟨fun y => halfSquare (s x) (s y),(halfSquare_smooth _).continuous.comp s.continuous⟩

include hu

theorem square_extension (hs : s ∈ heights u) (x : Sphere n) :
    extension u (centeredSquare s x) = composeHeight u (extension u s) (halfSquare (s x)) := by
  apply hu.extension_unique (hu.compose_smooth hs (halfSquare_smooth _)).homogeneous
  intro y
  change r u y.val * halfSquare (s x) (quotient u s y.val) = _
  rw [hu.quotient_unit]
  rfl

theorem square_mem (hs : s ∈ heights u) (x : Sphere n) : centeredSquare s x ∈ heights u := by
  change SmoothOne (extension u _)
  rw [hu.square_extension hs x]
  exact hu.compose_smooth hs (halfSquare_smooth _)

theorem square_first (hs : s ∈ heights u) (x : Sphere n) (D : Frame u x.val) :
    D.first (extension u (centeredSquare s x)) = 0 := by
  have hθ := ne_zero_of_mem_unit_sphere x
  have he : extension u s x.val / r u x.val = s x := hu.quotient_unit _ _
  rw [hu.square_extension hs]
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [D.first_zero hu hθ (hu.compose_smooth hs (halfSquare_smooth _)),composeHeight,he]
    simp [halfSquare]
  | succ i =>
    rw [D.first_succ hu hθ (hu.compose_smooth hs (halfSquare_smooth _)),
      hu.compose_derivative hs (halfSquare_smooth _) hθ,he,halfSquare_deriv]
    simp

theorem W_square (hs : s ∈ heights u) (x : Sphere n) (v : Space (n+1)) :
    W u (extension u (centeredSquare s x)) x.val v v =
      (fderiv ℝ (quotient u s) x.val v)^2 := by
  have hθ := ne_zero_of_mem_unit_sphere x
  have he : extension u s x.val / r u x.val = s x := hu.quotient_unit _ _
  rw [hu.square_extension hs,hu.W_compose hs (halfSquare_smooth _) hθ,he,
    halfSquare_deriv_two,halfSquare_deriv]
  simp only [halfSquare,sub_self,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,
    zero_add,one_mul,sq]
  rfl

omit hu in
theorem extension_one (u : Space (n+1) → ℝ) : extension u 1 = r u := by
  funext x
  simp [extension]

theorem one_mem : (1 : C(Sphere n, ℝ)) ∈ heights u := by
  change SmoothOne (extension u _)
  rw [extension_one]
  exact hu.r_one

theorem first_one (x : Sphere n) (D : Frame u x.val) :
    D.first (extension u 1) = EuclideanSpace.single 0 1 := by
  have hθ := ne_zero_of_mem_unit_sphere x
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [D.first_zero hu hθ hu.one_mem,extension_unit]
    simp [EuclideanSpace.single,(hu.r_pos hθ).ne']
  | succ i =>
    rw [D.first_succ hu hθ hu.one_mem]
    have he : (fun z => extension u 1 z / r u z) =ᶠ[𝓝 x.val] fun _ => (1:ℝ) := by
      filter_upwards [eventually_ne_nhds hθ] with z hz
      simp [extension,(hu.r_pos hz).ne']
    rw [he.fderiv_eq]
    simp [EuclideanSpace.single]

end StrictSupport
end KneserPoulsen
