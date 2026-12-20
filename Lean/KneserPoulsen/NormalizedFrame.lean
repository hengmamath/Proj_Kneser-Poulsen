module

public import KneserPoulsen.SecondLimit

/-!
§10.3. Limits of the inverse square root and of the normalization factor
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

variable (hu : RegularSupport u)

theorem modified_frame :
    Tendsto (fun j => (hu.frameAt j).frame) (modified u) (𝓝 1) := by
  have ht : Tendsto (fun j => CFC.sqrt (hu.frameAt j).second) (modified u) (𝓝 (CFC.sqrt 1)) := by
    refine (CFC.continuousOn_sqrt (1 : Matrix (Fin n) (Fin n) ℝ) (by simp)).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.mpr ⟨hu.modified_second, Eventually.of_forall fun j =>
      ((hu.frameAt j).second_pos (hu.strict_shrunk j.1)
        (norm_eq_of_mem_sphere j.2)).posSemidef.nonneg⟩
  rw [CFC.sqrt_one] at ht
  have hi : ContinuousAt Ring.inverse (1 : Matrix (Fin n) (Fin n) ℝ).det := by
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv,
      Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero
  have h := (continuousAt_matrix_inv _ hi).tendsto.comp ht
  rw [inv_one] at h
  exact h

theorem modified_det :
    Tendsto (fun j => (hu.frameAt j).second.det) (modified u) (𝓝 1) := by
  have hc : Continuous (fun a : Matrix (Fin n) (Fin n) ℝ => a.det) := continuous_id.matrix_det
  have h := (hc.tendsto _).comp hu.modified_second
  rwa [Matrix.det_one] at h

include hu in
theorem modified_volume :
    Tendsto (fun j => r (shrunk u j.1) j.2.val ^ n *
      volumeFactor (shrunk u j.1) j.2.val n) (modified u) (𝓝 1) := by
  refine hu.modified_sqrtR.congr fun j => ?_
  have hr := (hu.strict_shrunk j.1).r_pos (ne_zero_of_mem_unit_sphere j.2)
  rw [volumeFactor,pow_succ]
  field_simp

end RegularSupport
end KneserPoulsen
