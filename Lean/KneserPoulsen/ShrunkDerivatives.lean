module

public import KneserPoulsen.DeficitGeometry

/-!
§10.3–4. Derivatives after shrinkage and exact formulas at level one
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Hyperbolic Radial StrictSupport

namespace RegularSupport

variable [FiniteDimensional ℝ E] {u : E → ℝ} {x θ : E}

def shrunk (u : E → ℝ) (k : ℕ) (x : E) := Lift.u k (u x)

variable (hu : RegularSupport u) (k : ℕ)
include hu

omit [FiniteDimensional ℝ E] in
theorem strict_shrunk : StrictSupport (shrunk u k) := hu.strict k

theorem shrunk_gradient (hx : x ≠ 0) :
    gradient (shrunk u k) x = (1 - Lift.ε k) • gradient u x := by
  apply (toDual ℝ E).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  exact ((hu.smoothOne.diff hx).hasFDerivAt.const_smul (1 - Lift.ε k)).fderiv

theorem shrunk_hessian (hx : x ≠ 0) :
    fderiv ℝ (gradient (shrunk u k)) x = (1 - Lift.ε k) • fderiv ℝ (gradient u) x := by
  have he : gradient (shrunk u k) =ᶠ[𝓝 x] (1 - Lift.ε k) • gradient u :=
    (eventually_ne_nhds hx).mono fun _ hy => hu.shrunk_gradient k hy
  rw [he.fderiv_eq]
  exact ((hu.smoothOne.diff_gradient hx).hasFDerivAt.const_smul (1 - Lift.ε k)).fderiv

variable (hx : ‖x‖ = 1)

omit hu [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem shrunk_r (u : E → ℝ) (k : ℕ) (hx : ‖x‖ = 1) :
    r (shrunk u k) x = Lift.r k (u x) := r_unit _ hx

omit hu [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem shrunk_Z (u : E → ℝ) (k : ℕ) (hx : ‖x‖ = 1) :
    shrunk u k x / r (shrunk u k) x = Lift.Z k (u x) := by
  rw [shrunk_r u k hx]
  rfl

variable (h : u x = 1)
include hx h

theorem plateau_gradient : gradient (shrunk u k) x = Lift.u k 1 • x := by
  rw [hu.shrunk_gradient k (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)),
    (hu.plateau_derivatives hx h).1, Lift.u, mul_one]

theorem plateau_sqrtR : Real.sqrt (R (shrunk u k) x) = r (shrunk u k) x := by
  rw [R, hu.plateau_gradient k hx h, norm_smul, Real.norm_eq_abs, hx, mul_one, sq_abs,
    shrunk_r u k hx, h]
  rfl

theorem plateau_II {v w : E} (hv : ⟪x,v⟫ = 0) (hw : ⟪x,w⟫ = 0) :
    II (shrunk u k) x v w = Lift.u k 1 * g (shrunk u k) x v w := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)
  have hd : fderiv ℝ (shrunk u k) x v = 0 := by
    rw [← inner_gradient_left, hu.plateau_gradient k hx h, real_inner_smul_left, hv, mul_zero]
  rw [(hu.strict_shrunk k).II_formula hn, (hu.strict_shrunk k).metric_formula hx hv hw,
    hd, zero_mul, zero_div, sub_zero, hu.plateau_sqrtR k hx h, hu.shrunk_hessian k hn,
    smul_apply, (hu.plateau_derivatives hx h).2, hv, zero_smul, sub_zero, real_inner_smul_left,
    Lift.u, mul_one, sq, mul_div_assoc]

end RegularSupport
end KneserPoulsen
