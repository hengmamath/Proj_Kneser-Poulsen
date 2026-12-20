module

public import KneserPoulsen.WeakSmall

/-!
Polynomial interpolation removes the smallness requirement in the change of variables argument.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Polynomial
open scoped Topology ContDiff

namespace KneserPoulsen

namespace WeakJacobian

open scoped NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : ℝ≥0} {f g : E → E}

variable [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]

open scoped Polynomial

theorem stable_polynomial (K : ℝ≥0) {N : ℕ} (p : (E →L[ℝ] E) → ℝ[X])
    (hp : ∀ A, (p A).natDegree ≤ N)
    (he : ∀ᶠ t : ℝ in atTop, Stable m K (fun A => (p A).eval t)) (s : ℝ) :
    Stable m K (fun A => (p A).eval s) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 he
  let S := Finset.range (N+1)
  let v := fun i : ℕ => b+(i:ℝ)
  have hi : Function.Injective v := fun _ _ h => Nat.cast_injective (add_left_cancel h)
  have hh (A : E →L[ℝ] E) :
      (p A).eval s = ∑ i ∈ S, (Lagrange.basis S v i).eval s * (p A).eval (v i) := by
    have hd : (p A).degree < ↑S.card := by
      rw [show S.card = N+1 from Finset.card_range _]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hp A)))
    have h := Lagrange.eq_interpolate hi.injOn hd
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,mul_comm] using
      congrArg (eval s) h
  simp_rw [hh]
  exact stable_sum S fun i _ => (hb (v i) (le_add_of_nonneg_right (by positivity))).smul _

theorem stable_shift_linear (K : ℝ≥0) (T : E →L[ℝ] E) (s : ℝ) :
    Stable m K (fun A => (s • ContinuousLinearMap.id ℝ E + T.comp A).det) := by
  let p := fun A : E →L[ℝ] E => (-(T.comp A).toLinearMap).charpoly
  have he (A : E →L[ℝ] E) (t : ℝ) :
      (p A).eval t = (t • ContinuousLinearMap.id ℝ E + T.comp A).det := by
    unfold p
    rw [LinearMap.eval_charpoly,sub_neg_eq_add,Algebra.algebraMap_eq_smul_one]
    rfl
  have hh : ∀ᶠ t : ℝ in atTop, Stable m K (fun A => (p A).eval t) := by
    obtain ⟨δ,hδ,h⟩ := stable_small m K
    filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (‖T‖*K/δ)] with t ht ht'
    have hs : ‖t⁻¹ • T‖ * K < δ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),mul_assoc,
        inv_mul_lt_iff₀ ht]
      exact (div_lt_iff₀ hδ).mp ht'
    have hg (A : E →L[ℝ] E) : (p A).eval t = t^Module.finrank ℝ E *
        (ContinuousLinearMap.id ℝ E + (t⁻¹ • T).comp A).det := by
      rw [he,← Radial.det_smul, smul_add, ContinuousLinearMap.smul_comp,
        smul_inv_smul₀ ht.ne']
    simp_rw [hg]
    exact (h _ hs).smul _
  simpa only [he] using stable_polynomial m K (N := Module.finrank ℝ E) p
    (fun A => (LinearMap.charpoly_natDegree _).le) hh s

theorem stable_unit (K : ℝ≥0) (T : E →L[ℝ] E) :
    Stable m K (fun A => (ContinuousLinearMap.id ℝ E + T.comp A).det) := by
  simpa only [one_smul] using stable_shift_linear m K T 1

end WeakJacobian
end KneserPoulsen
