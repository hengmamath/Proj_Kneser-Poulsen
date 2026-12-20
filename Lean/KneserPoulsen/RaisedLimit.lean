module

public import KneserPoulsen.NormalizedFrame

/-!
§10.3. Uniform limits for the first and second derivatives of the raised height

Only the two normalized derivatives of φ need to be bounded. The
quotient a/Z can be arbitrarily large.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Filter
open scoped Filter

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

theorem modified_profile (u : Space (n+1) → ℝ) :
    IsBoundedUnder (· ≤ ·) (modified u)
      (norm ∘ fun j => Lift.Z j.1 (u j.2.val) * deriv (Lift.φ j.1) (Lift.Z j.1 (u j.2.val)) /
        Lift.a j.1 (u j.2.val)) ∧
    IsBoundedUnder (· ≤ ·) (modified u)
      (norm ∘ fun j => Lift.Z j.1 (u j.2.val) ^ 2 *
        deriv (deriv (Lift.φ j.1)) (Lift.Z j.1 (u j.2.val)) / Lift.a j.1 (u j.2.val)) := by
  obtain ⟨C,_,h⟩ := Lift.φ_bounds
  exact ⟨isBoundedUnder_of_eventually_le (a := C) ((modified_large u).mono fun j hj =>
    (Real.norm_eq_abs _).trans_le (h j.1 _ hj).1),
    isBoundedUnder_of_eventually_le (a := C) ((modified_large u).mono fun j hj =>
    (Real.norm_eq_abs _).trans_le (h j.1 _ hj).2)⟩

variable (hu : RegularSupport u)

theorem modified_raised_derivative (i : Fin n) :
    Tendsto (fun j => (hu.frameAt j).first
      (composeHeight (shrunk u j.1) (shrunk u j.1) (Lift.φ j.1)) i.succ / Lift.a j.1 (u j.2.val))
      (modified u) (𝓝 0) := by
  refine ((hu.modified_first i).zero_mul_isBoundedUnder_le (modified_profile u).1).congr' ?_
  filter_upwards [modified_large u] with j hj
  have hz := (Lift.L_pos _).trans_le hj
  have ha := hz.trans_le (Lift.Z_le_a j.1 (u j.2.val))
  rw [(hu.frameAt j).compose_first_succ (hu.strict_shrunk j.1)
    (ne_zero_of_mem_unit_sphere j.2), shrunk_Z _ _ (norm_eq_of_mem_sphere _)]
  field_simp

private theorem normalize_form {Z a b c s t d l e : ℝ} (hz : 0 < Z) (ha : 0 < a) :
    e + (l/Z*d-e) * (Z*b/a) + (s/Z*(t/Z)) * (Z^2*c/a) =
      (b*(l*d) + (a-Z*b)*e + c*s*t) / a := by
  field_simp
  ring

theorem modified_raised_form_entry (i l : Fin n) :
    Tendsto (fun j => (hu.frameAt j).heightForm
        (composeHeight (shrunk u j.1) (shrunk u j.1) (Lift.φ j.1)) i l / Lift.a j.1 (u j.2.val))
      (modified u) (𝓝 (if i = l then 1 else 0)) := by
  have h := (hu.modified_length.mul (hu.modified_second_entry i l)).sub_const
    (if i = l then (1:ℝ) else 0)
  rw [one_mul, sub_self] at h
  have h₁ := (h.zero_mul_isBoundedUnder_le (modified_profile u).1).const_add
    (if i = l then (1:ℝ) else 0)
  have h₂ := (hu.modified_first i).mul (hu.modified_first l)
  rw [zero_mul] at h₂
  have ht := h₁.add (h₂.zero_mul_isBoundedUnder_le (modified_profile u).2)
  rw [add_zero,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [modified_large u] with j hj
  have hz := (Lift.L_pos _).trans_le hj
  have ha := hz.trans_le (Lift.Z_le_a j.1 (u j.2.val))
  rw [(hu.frameAt j).compose_form (hu.strict_shrunk j.1)
    (ne_zero_of_mem_unit_sphere j.2), shrunk_Z _ _ (norm_eq_of_mem_sphere _)]
  exact normalize_form hz ha

theorem modified_raised_form :
    Tendsto (fun j => (Lift.a j.1 (u j.2.val))⁻¹ • (hu.frameAt j).heightForm
        (composeHeight (shrunk u j.1) (shrunk u j.1) (Lift.φ j.1)))
      (modified u) (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← div_eq_inv_mul]
  exact hu.modified_raised_form_entry i l

end RegularSupport
end KneserPoulsen
