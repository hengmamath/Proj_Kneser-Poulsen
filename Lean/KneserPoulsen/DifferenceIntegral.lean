module

public import KneserPoulsen.DifferenceBound

/-!
Averaging commutes exactly with each finite difference operator.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Radial

variable {H F : E → ℝ} {x θ : E}

namespace LinearTest

variable (L : LinearTest E n) {a t d : ℝ} {q : E} {Z : E →L[ℝ] E}

open Metric MeasureTheory

variable [FiniteDimensional ℝ E] {K R η : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (φ : RadialKernel E η)

open ContinuousMap

def weighted : C(E,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ y, φ.density y * f y
  map_add' f g := by
    simp only [add_apply,mul_add]
    exact integral_add (φ.integrable_mul f.continuous) (φ.integrable_mul g.continuous)
  map_smul' c f := by
    simp only [smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm (φ.density _) c]
    rw [integral_const_mul]

theorem difference_integral (hc : Continuous H) (x : E) (t : ℝ) :
    L.difference (smooth φ H) x t = ∫ y, φ.density y * L.difference H (x-y) t := by
  let g : E → C(E,ℝ) := fun z => ⟨fun y => H (z-y),hc.comp (continuous_const.sub continuous_id)⟩
  let D : C(E,ℝ) :=
    (∑ i, (t^2)⁻¹ • (g (x + t • L.v i) + g (x - t • L.v i) - (2:ℝ) • g x)) +
      t⁻¹ • (g (x + t • L.w) - g x) + L.c • g x
  have hg (z) : weighted φ (g z) = smooth φ H z := (smooth_eq φ H z).symm
  have he (y) : D y = L.difference H (x-y) t := by
    simp only [D,add_apply,sum_apply,smul_apply,sub_apply,smul_eq_mul,g,coe_mk,
      difference,div_eq_inv_mul,sub_add_eq_add_sub,sub_right_comm _ y]
  calc
    _ = weighted φ D := by
      simp only [D,map_add,map_sum,map_smul,map_sub,hg,smul_eq_mul,difference,div_eq_inv_mul]
    _ = _ := by
      unfold weighted
      simp only [LinearMap.coe_mk,AddHom.coe_mk,he]

end LinearTest
end Radial
end KneserPoulsen
