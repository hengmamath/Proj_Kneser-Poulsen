module

public import KneserPoulsen.CompositionHessian

/-!
§10.3. A fixed smooth profile for the raised height

After rescaling, the threshold L no longer occurs in the transition
between the identity and the quadratic.
-/

@[expose] public section
noncomputable section
open Set Filter 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Lift

def profile (t : ℝ) := t + t ^ 2 * Real.smoothTransition (t - 1)

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_id.add ((contDiff_id.pow 2).mul (h.comp (contDiff_id.sub contDiff_const)))

theorem φ_eq (k : ℕ) : φ k = fun t => L k * profile (t / L k) := by
  funext t
  have hp := L_pos k
  rw [φ, profile]
  field_simp

theorem φ_smooth (k : ℕ) : ContDiff ℝ ∞ (φ k) := by
  rw [φ_eq]
  exact contDiff_const.mul (profile_smooth.comp (contDiff_id.div_const _))

theorem profile_deriv_smooth : ContDiff ℝ ∞ (deriv profile) :=
  (contDiff_infty_iff_deriv.mp profile_smooth).2

theorem φ_deriv (k : ℕ) : deriv (φ k) = fun t => deriv profile (t / L k) := by
  funext t
  have hp := L_pos k
  have h := (((profile_smooth.differentiable (by simp)) _).hasDerivAt.comp t
    ((hasDerivAt_id' t).div_const (L k))).const_mul (L k)
  rw [φ_eq]
  exact h.deriv.trans (by field_simp)

theorem φ_deriv₂ (k : ℕ) :
    deriv (deriv (φ k)) = fun t => deriv (deriv profile) (t / L k) / L k := by
  rw [φ_deriv]
  funext t
  have h := ((profile_deriv_smooth.differentiable (by simp)) _).hasDerivAt.comp t
    ((hasDerivAt_id' t).div_const (L k))
  exact h.deriv.trans (by ring)

theorem profile_quadratic {t : ℝ} (ht : 2 < t) :
    profile t = t + t ^ 2 ∧ deriv profile t = 1 + 2*t ∧ deriv (deriv profile) t = 2 := by
  have he : profile =ᶠ[𝓝 t] fun y => y + y ^ 2 := by
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [profile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hd : deriv (fun x : ℝ => x + x ^ 2) = fun x => 1 + 2*x := by
    funext x
    simp
  refine ⟨he.eq_of_nhds, ?_, ?_⟩
  · rw [he.deriv_eq, hd]
  · rw [he.deriv.deriv_eq, hd]
    simp

theorem φ_identity {k : ℕ} {t : ℝ} (ht : t < L k) :
    φ k t = t ∧ deriv (φ k) t = 1 ∧ deriv (deriv (φ k)) t = 0 := by
  have he : φ k =ᶠ[𝓝 t] id := by
    filter_upwards [gt_mem_nhds ht] with x hx
    rw [φ, Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((div_le_one (L_pos k)).mpr hx.le)), mul_zero, add_zero, id]
  exact ⟨he.eq_of_nhds, he.deriv_eq.trans (hasDerivAt_id t).deriv, by
    rw [he.deriv.deriv_eq, show deriv (id : ℝ → ℝ) = fun _ => 1 by funext x; simp]; simp⟩

end Lift
end KneserPoulsen
