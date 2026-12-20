module

public import KneserPoulsen.IdealDirection
public import KneserPoulsen.AreaTransfer

/-!
§3.1. The plane, normal and ambient heights

The radius r is extended with degree one, R with degree zero. All
functions below are therefore defined without choosing sphere charts.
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

def r (u : E → ℝ) (θ : E) := Real.sqrt (‖θ‖ ^ 2 - u θ ^ 2)

def R (u : E → ℝ) (θ : E) := 1 - ‖gradient u θ‖ ^ 2

def b (u : E → ℝ) (θ : E) := (r u θ)⁻¹ • θ

def N (u : E → ℝ) (θ : E) := timeAxis (gradient u θ)

def z (u : E → ℝ) (w θ : E) := (κ w * u θ - ⟪w, θ⟫) / r u θ

def L (u : E → ℝ) (w θ : E) := (κ w - ⟪w, gradient u θ⟫) / Real.sqrt (R u θ)

def sinhρ (u : E → ℝ) (p θ : E) := ‖normalRay u p θ‖ / Real.sqrt (R u θ)

def volumeFactor (u : E → ℝ) (θ : E) (n : ℕ) :=
  Real.sqrt (R u θ) / r u θ ^ (n+1)

def curvature (u : E → ℝ) (θ : E) (n : ℕ) :=
  (r u θ / Real.sqrt (R u θ)) ^ (n+2) * (A u θ).det

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem r_unit (u : E → ℝ) (hθ : ‖θ‖ = 1) : r u θ = Real.sqrt (1 - u θ ^ 2) := by
  rw [r, hθ, one_pow]

omit [FiniteDimensional ℝ E] in
theorem z_origin (u : E → ℝ) (θ : E) : z u 0 θ = u θ / r u θ := by
  simp [z, κ_zero]

omit [FiniteDimensional ℝ E] in
theorem z_axis (u : E → ℝ) (hp : ‖p‖ < 1) (θ : E) :
    z u (timeAxis p) θ = κ (timeAxis p) * (u θ - ⟪p, θ⟫) / r u θ := by
  have h : ⟪timeAxis p, θ⟫ = κ (timeAxis p) * ⟪p, θ⟫ :=
    (congrArg (fun v : E => ⟪v, θ⟫) (timeAxis_eq hp)).trans (real_inner_smul_left _ _ _)
  rw [z, h, mul_sub]

variable (hu : StrictSupport u)
include hu

omit [FiniteDimensional ℝ E] in
theorem r_homogeneous : DegreeOne (r u) := by
  intro t ht x
  rw [r, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu.homogeneous t ht,
    smul_eq_mul, mul_pow, mul_pow, ← mul_sub, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht.le, r, smul_eq_mul]

theorem r_sq_pos (hθ : θ ≠ 0) : 0 < ‖θ‖ ^ 2 - u θ ^ 2 := by
  have h : |u θ| < ‖θ‖ := by
    rw [← hu.contact hθ]
    exact (abs_real_inner_le_norm _ _).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hθ) (hu.norm_contact hθ))
  obtain ⟨ha, hb⟩ := _root_.abs_lt.mp h
  nlinarith

theorem r_sq (hθ : θ ≠ 0) : r u θ ^ 2 = ‖θ‖ ^ 2 - u θ ^ 2 :=
  Real.sq_sqrt (hu.r_sq_pos hθ).le

theorem r_pos (hθ : θ ≠ 0) : 0 < r u θ := Real.sqrt_pos.mpr (hu.r_sq_pos hθ)

theorem R_pos (hθ : θ ≠ 0) : 0 < R u θ := by
  unfold R
  nlinarith [hu.norm_contact hθ, norm_nonneg (gradient u θ)]

theorem sqrtR_pos (hθ : θ ≠ 0) : 0 < Real.sqrt (R u θ) := Real.sqrt_pos.mpr (hu.R_pos hθ)

theorem r_smooth (hθ : θ ≠ 0) : ContDiffAt ℝ ∞ (r u) θ :=
  ((contDiff_norm_sq ℝ).contDiffAt.sub ((hu.smooth _ hθ).pow 2)).sqrt (hu.r_sq_pos hθ).ne'

theorem sqrtR_smooth (hθ : θ ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => Real.sqrt (R u x)) θ :=
  (contDiffAt_const.sub ((hu.smooth_gradient hθ).norm_sq ℝ)).sqrt (hu.R_pos hθ).ne'

theorem N_smooth (hθ : θ ≠ 0) : ContDiffAt ℝ ∞ (N u) θ :=
  ((hu.sqrtR_smooth hθ).inv (hu.sqrtR_pos hθ).ne').smul (hu.smooth_gradient hθ)

theorem κ_N (hθ : θ ≠ 0) : κ (N u θ) = (Real.sqrt (R u θ))⁻¹ :=
  κ_timeAxis (hu.norm_contact hθ)

theorem z_smooth (w : E) (hθ : θ ≠ 0) : ContDiffAt ℝ ∞ (z u w) θ :=
  ((contDiffAt_const.mul (hu.smooth _ hθ)).sub
    (innerSL ℝ w).contDiff.contDiffAt).div (hu.r_smooth hθ) (hu.r_pos hθ).ne'

omit [FiniteDimensional ℝ E] in
theorem z_homogeneous (w : E) : DegreeZero (z u w) := by
  intro t ht x
  rw [z, hu.homogeneous t ht, hu.r_homogeneous t ht, smul_eq_mul, smul_eq_mul,
    real_inner_smul_right, mul_left_comm, ← mul_sub, mul_div_mul_left _ _ ht.ne']
  rfl

theorem z_pos (hp : ‖p‖ < 1) (hg : Separated u p) (hθ : ‖θ‖ = 1) :
    0 < z u (timeAxis p) θ := by
  rw [z_axis _ hp]
  exact div_pos (mul_pos (κ_pos _) (sub_pos.mpr (hg _ hθ)))
    (hu.r_pos (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)))

theorem L_pos (w : E) (hθ : θ ≠ 0) : 0 < L u w θ :=
  div_pos (sub_pos.mpr (inner_lt_κ _ (hu.norm_contact hθ).le)) (hu.sqrtR_pos hθ)

theorem sinhρ_pos (hg : Separated u p) (hθ : θ ≠ 0) : 0 < sinhρ u p θ :=
  div_pos (norm_pos_iff.mpr (hu.normalRay_ne hg hθ)) (hu.sqrtR_pos hθ)

theorem volumeFactor_pos (hθ : θ ≠ 0) (n : ℕ) : 0 < volumeFactor u θ n :=
  div_pos (hu.sqrtR_pos hθ) (pow_pos (hu.r_pos hθ) _)

theorem curvature_positive (hθ : ‖θ‖ = 1) (n : ℕ) : 0 < curvature u θ n := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  exact mul_pos (pow_pos (div_pos (hu.r_pos hn) (hu.sqrtR_pos hn)) _) (hu.det_A_pos hθ)

end StrictSupport
end KneserPoulsen
