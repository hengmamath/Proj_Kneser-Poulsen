module

public import KneserPoulsen.LowerTests

/-!
Constant-coefficient linear inequalities evaluated by centered and forward differences.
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

/-- A positive semidefinite second-order part, a first-order part, and a scalar term. -/
structure LinearTest (E : Type) (n : ℕ) where
  v : Fin n → E
  w : E
  c : ℝ

namespace LinearTest

variable (L : LinearTest E n) {a t d : ℝ} {q : E} {Z : E →L[ℝ] E}

def value (a : ℝ) (q : E) (Z : E →L[ℝ] E) :=
  (∑ i, ⟪Z (L.v i),L.v i⟫) + ⟪q,L.w⟫ + L.c * a

def difference (H : E → ℝ) (x : E) (t : ℝ) :=
  (∑ i, (H (x + t • L.v i) + H (x - t • L.v i) - 2 * H x) / t^2) +
    (H (x + t • L.w) - H x) / t + L.c * H x

theorem difference_le (ht : 0 < t) (he : H x = F x)
    (hp : ∀ i, H (x + t • L.v i) ≤ F (x + t • L.v i))
    (hm : ∀ i, H (x - t • L.v i) ≤ F (x - t • L.v i))
    (hw : H (x + t • L.w) ≤ F (x + t • L.w)) :
    L.difference H x t ≤ L.difference F x t := by
  rw [difference,difference,he]
  exact add_le_add (add_le_add (Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (sub_le_sub (add_le_add (hp i) (hm i)) le_rfl) (sq_nonneg _))
    (div_le_div_of_nonneg_right (sub_le_sub hw le_rfl) ht.le)) le_rfl

theorem quadratic (ht : 0 < t) :
    L.difference (quadraticTest x a q Z) x t =
      L.value a q Z + t * ⟪Z L.w,L.w⟫ / 2 := by
  have h (v : E) :
      (quadraticTest x a q Z (x + t • v) + quadraticTest x a q Z (x - t • v) -
        2 * quadraticTest x a q Z x) / t^2 = ⟪Z v,v⟫ := by
    simp only [quadraticTest,add_sub_cancel_left,sub_sub_cancel_left,
      sub_self,inner_zero_right,map_zero,zero_div,add_zero,map_smul,map_neg,inner_neg_left,
      inner_neg_right,real_inner_smul_left,real_inner_smul_right]
    field_simp
    ring
  rw [difference,value]
  simp_rw [h]
  rw [quadraticTest_at,quadraticTest,add_sub_cancel_left,map_smul,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left]
  field_simp
  ring

theorem difference_neg (H : E → ℝ) (x : E) (t : ℝ) :
    L.difference (-H) x t = -L.difference H x t := by
  have h (v) : ((-H) (x + t • v) + (-H) (x - t • v) - 2 * (-H) x) / t^2 =
      -((H (x + t • v) + H (x - t • v) - 2 * H x) / t^2) := by
    simp only [Pi.neg_apply]
    ring
  simp only [difference,h,Finset.sum_neg_distrib]
  simp only [Pi.neg_apply]
  ring

theorem continuous_difference (hh : Continuous H) (t : ℝ) :
    Continuous (fun x => L.difference H x t) := by
  unfold difference
  fun_prop

end LinearTest
end Radial
end KneserPoulsen
