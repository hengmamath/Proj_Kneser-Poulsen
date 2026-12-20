module

public import KneserPoulsen.WeakMatrix

/-!
Block determinants give continuous formulas for weighted inverse minors, including singular matrices.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

namespace WeakJacobian

open scoped NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : ℝ≥0} {f g : E → E}

variable [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem stable_block (K : ℝ≥0) (b : Module.Basis ι ℝ E)
    (V : Matrix ι κ ℝ) (W : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
    Stable m K (fun A => (fromBlocks (LinearMap.toMatrix b b A.toLinearMap) V W D).det) := by
  let L : Matrix (ι ⊕ κ) ι ℝ := of fun i j => if i = Sum.inl j then 1 else 0
  let M := fromBlocks (0 : Matrix ι ι ℝ) V W D
  have he (U : Matrix ι ι ℝ) : M + L * U * Lᵀ = fromBlocks U V W D := by
    ext i j
    cases i <;> cases j <;> simp [M,L,Matrix.mul_apply,fromBlocks]
  have h := stable_affine_matrix m K b M L Lᵀ
  simp_rw [he] at h
  exact h

theorem stable_det (K : ℝ≥0) : Stable m K (fun A => A.det) := by
  simpa only [zero_smul,zero_add,ContinuousLinearMap.id_comp] using
    stable_shift_linear m K (ContinuousLinearMap.id ℝ E) 0

theorem det_block_inverse (U : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) (W : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (hU : IsUnit U) :
    (fromBlocks U V W D).det = U.det * (D - W * U⁻¹ * V).det := by
  let := hU.invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

variable {m}

theorem Stable.add {G H : (E →L[ℝ] E) → ℝ} (hg : Stable m K G) (hh : Stable m K H) :
    Stable m K (fun A => G A + H A) := by
  refine ⟨hg.1.add hh.1,?_⟩
  intro f F hf hF ht ψ hc hs
  have hi := hc.integrable_of_hasCompactSupport (μ := m) hs
  have he (u : E → E) (hu : LipschitzWith K u) :
      (∫ x, ψ x * (G (fderiv ℝ u x) + H (fderiv ℝ u x)) ∂m) =
        (∫ x, ψ x * G (fderiv ℝ u x) ∂m) + ∫ x, ψ x * H (fderiv ℝ u x) ∂m := by
    simp_rw [mul_add]
    exact integral_add (test_integrable m hg.1 hu hi) (test_integrable m hh.1 hu hi)
  simp_rw [he _ hf,fun j => he _ (hF j)]
  exact (hg.2 hf hF ht _ hc hs).add (hh.2 hf hF ht _ hc hs)

end WeakJacobian
end KneserPoulsen
