module

public import KneserPoulsen.HomogeneousHeight
public import KneserPoulsen.Rotations

/-!
§3.1. Pointwise orthonormal frames

The first vector is b. The remaining vectors span the tangent space.
Only the lift to the fixed ambient space will be differentiated.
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

structure Frame (u : Space (n+1) → ℝ) (θ : Space (n+1)) where
  basis : OrthonormalBasis (Fin (n+1)) ℝ (Space (n+1))
  first_vector : basis 0 = axis u θ

theorem frame_exists (hu : StrictSupport u) (hθ : θ ≠ 0) : Nonempty (Frame u θ) := by
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let x : Sphere n := ⟨e 0, mem_sphere_zero_iff_norm.mpr (e.orthonormal.1 0)⟩
  let y : Sphere n := ⟨axis u θ, mem_sphere_zero_iff_norm.mpr (hu.axis_unit hθ)⟩
  obtain ⟨T, hT⟩ := onSphere_transitive x y
  exact ⟨e.map T, congrArg Subtype.val hT⟩

namespace Frame

variable (D : Frame u θ)

/-- Spatial part of a frame vector after boosting back from the normal. -/
def q (i : Fin (n+1)) := boostLinear (N u θ) (D.basis i)

def t (i : Fin (n+1)) := ⟪N u θ, D.basis i⟫

def first (F : Space (n+1) → ℝ) : FirstJet n :=
  D.basis.repr (boostLinear (N u θ) (gradient F θ))

theorem metric (i j : Fin (n+1)) :
    ⟪D.q i, D.q j⟫ - D.t i * D.t j = if i = j then 1 else 0 := by
  rw [q, q, t, t, boostLinear_inner]
  by_cases he : i = j
  · subst j
    simp only [real_inner_self_eq_norm_sq, D.basis.orthonormal.1, one_pow, ite_true]
  rw [ite_eq_right he]
  exact D.basis.orthonormal.2 he

theorem first_apply (F : Space (n+1) → ℝ) (i : Fin (n+1)) :
    D.first F i = fderiv ℝ F θ (D.q i) := by
  rw [first, OrthonormalBasis.repr_apply_apply, ← boostLinear_symmetric, real_inner_comm,
    inner_gradient_left, q]

theorem first_inner (F G : Space (n+1) → ℝ) :
    ⟪D.first F, D.first G⟫ =
      ⟪gradient F θ, gradient G θ⟫ + ⟪N u θ, gradient F θ⟫ * ⟪N u θ, gradient G θ⟫ := by
  rw [first, first, D.basis.repr.inner_map_map]
  linarith [boostLinear_inner (N u θ) (gradient F θ) (gradient G θ)]

variable (hu : StrictSupport u) (hθ : θ ≠ 0)

include hu hθ

theorem q_zero : D.q 0 = b u θ := by rw [q, D.first_vector, hu.axis_spatial hθ]

theorem t_zero : D.t 0 = u θ / r u θ := by rw [t, D.first_vector, hu.axis_time hθ]

theorem t_eq (i : Fin (n+1)) : D.t i = ⟪gradient u θ, D.q i⟫ := by
  rw [q, ← boostLinear_symmetric, hu.boostLinear_contact hθ]
  rfl

theorem q_tangent (i : Fin n) : ⟪θ, D.q i.succ⟫ = u θ * D.t i.succ := by
  have h := D.metric 0 i.succ
  rw [D.q_zero hu hθ, D.t_zero hu hθ, b, real_inner_smul_left, ite_eq_right
    (Fin.succ_ne_zero i).symm, sub_eq_zero, div_eq_inv_mul, mul_assoc] at h
  exact mul_left_cancel₀ (inv_ne_zero (hu.r_pos hθ).ne') h

theorem first_zero {F : Space (n+1) → ℝ} (hf : SmoothOne F) :
    D.first F 0 = F θ / r u θ := by
  rw [D.first_apply, D.q_zero hu hθ, b, map_smul, hf.homogeneous.euler (hf.diff hθ),
    smul_eq_mul, div_eq_inv_mul]

theorem first_ambient (w : Space (n+1)) :
    D.first (ambient u w) = D.basis.repr (-rest (N u θ) w (κ w)) := by
  rw [first, hu.ambient_gradient hθ, map_sub, map_smul, hu.boostLinear_contact hθ,
    rest, neg_sub]

theorem first_ambient_zero (w : Space (n+1)) : D.first (ambient u w) 0 = z u w θ :=
  D.first_zero hu hθ (hu.ambient_smooth w)

theorem ambient_inner (w v : Space (n+1)) :
    ⟪D.first (ambient u w), D.first (ambient u v)⟫ =
      L u w θ * L u v θ - (κ w * κ v - ⟪w, v⟫) := by
  rw [D.first_ambient hu hθ, D.first_ambient hu hθ, D.basis.repr.inner_map_map,
    inner_neg_left, inner_neg_right, neg_neg, rest_inner, hu.time_observer hθ,
    hu.time_observer hθ]
  ring

theorem ambient_length (w : Space (n+1)) :
    jetLength (D.first (ambient u w)) = L u w θ := by
  apply (sq_eq_sq₀ (jetLength_pos _).le (hu.L_pos _ hθ).le).mp
  rw [jetLength_sq, ← real_inner_self_eq_norm_sq, D.ambient_inner hu hθ, real_inner_self_eq_norm_sq,
    ← sq, ← sq, κ_sq]
  ring

theorem axis_norm (hp : ‖p‖ < 1) (hg : Separated u p) (hh : ‖θ‖ = 1) :
    ‖D.first (ambient u (timeAxis p))‖ = sinhρ u p θ := by
  have hl := jetLength_sq (D.first (ambient u (timeAxis p)))
  rw [D.ambient_length hu hθ, hu.polar_sq hp hh hg] at hl
  exact (sq_eq_sq₀ (norm_nonneg _) (hu.sinhρ_pos hg hθ).le).mp (add_left_cancel hl.symm)

end Frame
end StrictSupport
end KneserPoulsen
