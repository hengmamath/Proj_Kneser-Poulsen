module

public import KneserPoulsen.CenterDerivative

/-!
§10.3. The second line of (formdiff) on the round tangent space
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

variable (hu : StrictSupport u) (hθ : ‖θ‖ = 1) {v : E} (hv : ⟪θ,v⟫ = 0)
include hu hθ

theorem one_add_height_sq :
    1 + (u θ / r u θ) ^ 2 = 1 / r u θ ^ 2 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have hr := hu.r_pos hn
  have hs := hu.r_sq hn
  rw [hθ,one_pow] at hs
  field_simp
  linarith

include hv

theorem time_tangent :
    fderiv ℝ (fun x => u x / r u x) θ v = fderiv ℝ u θ v / r u θ ^ 3 := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
  have hr := hu.r_pos hn
  have hs := hu.r_sq hn
  rw [hθ,one_pow] at hs
  apply mul_left_cancel₀ hr.ne'
  rw [hu.b_time_scaled hn, hu.r_derivative hn, hv]
  field_simp
  linear_combination fderiv ℝ u θ v * hs

theorem metric_time :
    g u θ v v = (1 + (u θ / r u θ) ^ 2) * ‖v‖ ^ 2 -
      (fderiv ℝ (fun x => u x / r u x) θ v) ^ 2 / (1 + (u θ / r u θ) ^ 2) := by
  have hr := hu.r_pos (norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm))
  rw [hu.metric_formula hθ hv hv, real_inner_self_eq_norm_sq, hu.time_tangent hθ hv,
    hu.one_add_height_sq hθ]
  field_simp

theorem tangent_nonneg : 0 ≤ g u θ v v ∧ 0 ≤ II u θ v v := by
  by_cases he : v = 0
  · have hn := norm_pos_iff.mp (zero_lt_one.trans_eq hθ.symm)
    simp [he, g, hu.II_formula hn]
  exact ⟨(hu.g_pos hθ hv he).le, (hu.II_pos hθ hv he).le⟩

end StrictSupport
end KneserPoulsen
