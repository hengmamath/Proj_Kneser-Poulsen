module

public import KneserPoulsen.BoxStokes
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration with the first box coordinate separated

The measure on a finite Pi type is the product of the measures of
its coordinates. These formulas also hold for degenerate intervals.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {a b : Fin n → ℝ} {r s : ℝ}

def head (r : ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons r x

@[simp] theorem head_zero (r : ℝ) (x : Fin n → ℝ) : head r x 0 = r := rfl

@[simp] theorem head_succ (r : ℝ) (x : Fin n → ℝ) (i : Fin n) : head r x i.succ = x i :=
  Fin.cons_succ _ _ _

@[simp] theorem head_le {x y : Fin n → ℝ} :
    head r x ≤ head s y ↔ r ≤ s ∧ x ≤ y := Fin.cons_le_cons (α := fun _ => ℝ)

@[simp] theorem head_tail (r : ℝ) (x : Fin n → ℝ) :
    head r x ∘ Fin.succ = x := funext (head_succ _ _)

theorem head_continuous {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → Fin n → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => head (f x) (g x) :=
  hf.finCons (A := fun _ => ℝ) hg

theorem product_box {F : (Fin (n+1) → ℝ) → ℂ} :
    (∫ x in Icc (head r a) (head s b), F x) =
      ∫ z in Icc r s ×ˢ Icc a b, F (head z.1 z.2) ∂(volume.prod volume) := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n+1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm
  have h : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm _
  have he (z : ℝ × (Fin n → ℝ)) : e z = head z.1 z.2 := by
    change Fin.insertNth (α := fun _ => ℝ) (0 : Fin (n+1)) z.1 z.2 = _
    exact Fin.insertNth_zero' _ _
  have hp : e ⁻¹' Icc (head r a) (head s b) = Icc r s ×ˢ Icc a b := by
    ext z
    simp only [mem_preimage, mem_Icc, mem_prod, he, head_le]
    tauto
  rw [← h.setIntegral_preimage_emb e.measurableEmbedding, hp, Measure.volume_eq_prod]
  simp_rw [he]

theorem integral_head {F : (Fin (n+1) → ℝ) → ℂ} (hf : Continuous F) :
    (∫ x in Icc (head r a) (head s b), F x) =
      ∫ t in Icc r s, ∫ y in Icc a b, F (head t y) := by
  rw [product_box]
  exact setIntegral_prod _ ((hf.comp (head_continuous continuous_fst
    continuous_snd)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

theorem integral_head_rev {F : (Fin (n+1) → ℝ) → ℂ} (hf : Continuous F) :
    (∫ x in Icc (head r a) (head s b), F x) =
      ∫ y in Icc a b, ∫ t in Icc r s, F (head t y) := by
  rw [integral_head hf]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.comp (head_continuous continuous_fst continuous_snd)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

end Stokes
end KneserPoulsen
