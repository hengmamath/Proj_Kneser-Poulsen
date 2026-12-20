module

public import KneserPoulsen.ProfileBounds

/-!
§10.3. The raised height and its exact geometric data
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

variable (hu : StrictSupport u)

def raised (hu : StrictSupport u) (k : ℕ) : C(Sphere n, ℝ) where
  toFun x := Lift.φ k (hu.ambientHeight 0 x)
  continuous_toFun := (Lift.φ_smooth k).continuous.comp (hu.ambientHeight 0).continuous

theorem ambient_origin (u : Space (n+1) → ℝ) : ambient u 0 = u := by
  funext x
  simp [ambient, κ_zero]

theorem extension_origin : extension u (hu.ambientHeight 0) = u :=
  (hu.extension_ambient 0).trans (ambient_origin u)

theorem extension_raised (k : ℕ) :
    extension u (hu.raised k) = composeHeight u u (Lift.φ k) := by
  apply hu.extension_unique (hu.compose_smooth hu.smoothOne (Lift.φ_smooth k)).homogeneous
  intro x
  change r u x.val * _ = r u x.val * Lift.φ k (z u 0 x.val)
  rw [z_origin]

theorem raised_mem (k : ℕ) : hu.raised k ∈ heights u := by
  change SmoothOne (extension u _)
  rw [hu.extension_raised]
  exact hu.compose_smooth hu.smoothOne (Lift.φ_smooth k)

include hu in
theorem W_origin (hθ : θ ≠ 0) (v w : Space (n+1)) :
    W u u θ v w = (1 / Real.sqrt (R u θ)) * II u θ v w := by
  have he := hu.W_ambient hθ 0 v w
  simpa only [ambient_origin, L, κ_zero, inner_zero_left, sub_zero] using he

namespace Frame

variable (D : Frame u θ) (hθ : θ ≠ 0) (k : ℕ)

include hu hθ

theorem compose_first_zero :
    D.first (composeHeight u u (Lift.φ k)) 0 = Lift.φ k (u θ / r u θ) := by
  rw [D.first_zero hu hθ (hu.compose_smooth hu.smoothOne (Lift.φ_smooth k)), composeHeight,
    mul_div_cancel_left₀ _ (hu.r_pos hθ).ne']

theorem compose_first_succ (i : Fin n) :
    D.first (composeHeight u u (Lift.φ k)) i.succ =
      deriv (Lift.φ k) (u θ / r u θ) * D.first u i.succ := by
  rw [D.first_succ hu hθ (hu.compose_smooth hu.smoothOne (Lift.φ_smooth k)),
    hu.compose_derivative hu.smoothOne (Lift.φ_smooth k) hθ, D.first_succ hu hθ hu.smoothOne]

theorem compose_form (i j : Fin n) :
    D.heightForm (composeHeight u u (Lift.φ k)) i j =
      deriv (Lift.φ k) (u θ / r u θ) * (1 / Real.sqrt (R u θ) * D.second i j) +
      (Lift.φ k (u θ / r u θ) - u θ / r u θ * deriv (Lift.φ k) (u θ / r u θ)) *
        (if i = j then 1 else 0) +
      deriv (deriv (Lift.φ k)) (u θ / r u θ) * D.first u i.succ * D.first u j.succ := by
  rw [heightForm, Matrix.of_apply, hu.W_compose hu.smoothOne (Lift.φ_smooth k) hθ,
    D.orthonormal hu hθ, hu.W_origin hθ, D.first_succ hu hθ hu.smoothOne,
    D.first_succ hu hθ hu.smoothOne]
  rfl

theorem compose_jet_eq (hlt : u θ / r u θ < Lift.L k) :
    D.jet (composeHeight u u (Lift.φ k)) = D.jet u := by
  obtain ⟨h,h₁,h₂⟩ := Lift.φ_identity hlt
  have hf : D.first (composeHeight u u (Lift.φ k)) = D.first u := by
    ext i
    cases i using Fin.cases with
    | zero => rw [D.compose_first_zero hu hθ, h, D.first_zero hu hθ hu.smoothOne]
    | succ i => rw [D.compose_first_succ hu hθ, h₁, one_mul]
  have hw : D.heightForm (composeHeight u u (Lift.φ k)) = D.heightForm u := by
    ext i j
    rw [D.compose_form hu hθ, h, h₁, h₂, heightForm, Matrix.of_apply, hu.W_origin hθ]
    simp [second]
  rw [jet, jet, hf, hw]

end Frame
end StrictSupport
end KneserPoulsen
