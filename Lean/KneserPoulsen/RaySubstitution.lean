module

public import KneserPoulsen.RayEvaluation
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# A change of variables from the positive ray to the unit interval

The transformation gives both absolute integrability and equality of
the integrals. The two missing endpoints have zero Lebesgue measure.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}

namespace Ray

variable {a x y l r b : ℝ}

open MeasureTheory

def fraction (x : ℝ) := x / (1+x)

theorem fraction_image : fraction '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : 0 < x := hx
    refine ⟨div_pos hx' (by positivity), (div_lt_one (by positivity)).mpr ?_⟩
    linarith
  · rintro ⟨ht, ht'⟩
    have hp := sub_pos.mpr ht'
    refine ⟨t / (1-t), div_pos ht hp, ?_⟩
    rw [fraction, show 1 + t / (1-t) = 1 / (1-t) by field_simp; ring]
    field_simp

theorem fraction_inj : InjOn fraction (Ioi 0) := by
  intro x hx y hy he
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [fraction, fraction, div_eq_div_iff (by positivity) (by positivity)] at he
  linarith

theorem fraction_deriv (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
    HasDerivWithinAt fraction (1 / (1+x)^2) (Ioi 0) x := by
  have hx' : 0 < x := hx
  have h := (hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add 1) (by positivity)
  rw [show 1 * (1+x) - x * 1 = 1 by ring] at h
  exact h.hasDerivWithinAt

theorem substitute {g f : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (he : ∀ t : ℝ, 0 < t → (1 / (1+t)^2) * g (fraction t) = f t) :
    IntegrableOn f (Ioi 0) volume ∧
      (∫ t in Ioi (0 : ℝ), f t) = ∫ t in (0 : ℝ)..1, g t := by
  have hf : EqOn (fun x => |1 / (1+x)^2| • g (fraction x)) f (Ioi (0 : ℝ)) := by
    intro t ht
    dsimp only
    rw [abs_of_nonneg (by positivity), smul_eq_mul, he t ht]
  have hi : IntegrableOn g (fraction '' Ioi 0) volume := by
    rw [fraction_image]
    rw [intervalIntegrable_iff, uIoc_of_le zero_le_one] at hg
    exact hg.mono_set Ioo_subset_Ioc_self
  refine ⟨((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    fraction_deriv fraction_inj g).mp hi).congr_fun hf measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hf, ← integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi fraction_deriv fraction_inj, fraction_image,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

end Ray
end KneserPoulsen
