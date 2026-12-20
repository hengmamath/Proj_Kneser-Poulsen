module

public import KneserPoulsen.BoxSlice

/-!
# The four edges in the height parameters

The two height coordinates come first. The orientation of the second
pair of faces contributes a minus sign.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {a b : Fin n → ℝ} {r s u v : ℝ}

theorem cut_zero (x : Fin n → ℝ) (r : ℝ) :
    head r x ∘ (0 : Fin (n+1)).succAbove = x := by
  ext i
  simp

theorem cut_succ (x : Fin (n+1) → ℝ) (r : ℝ) (i : Fin (n+1)) :
    head r x ∘ i.succ.succAbove = head r (x ∘ i.succAbove) := by
  ext j
  cases j using Fin.cases <;> simp [Fin.succ_succAbove_succ]

theorem ins_zero (x : Fin n → ℝ) (r : ℝ) :
    Fin.insertNth (α := fun _ => ℝ) 0 r x = head r x := Fin.insertNth_zero' r x

theorem ins_succ (x : Fin n → ℝ) (r s : ℝ) (i : Fin (n+1)) :
    Fin.insertNth (α := fun _ => ℝ) i.succ s (head r x) =
      head r (Fin.insertNth (α := fun _ => ℝ) i s x) :=
  Fin.insertNth_succ_cons i s r x

theorem continuous_insert (i : Fin (n+1)) (r : ℝ) :
    Continuous (fun y : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i r y) := by
  apply continuous_pi
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simp only [Fin.insertNth_apply_same]
    exact continuous_const
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  simp only [Fin.insertNth_apply_succAbove]
  exact continuous_apply _

variable {Ω : (Fin (n+2) → ℝ) → (Fin (n+2) → ℝ) [⋀^Fin (n+1)]→L[ℝ] ℂ}

def edge (Ω : (Fin (n+2) → ℝ) → (Fin (n+2) → ℝ) [⋀^Fin (n+1)]→L[ℝ] ℂ)
    (i : Fin (n+2)) (r u : ℝ) (y : Fin n → ℝ) : ℂ :=
  Ω (head r (head u y)) (i.removeNth basisVector)

theorem flux_zero (hd : Differentiable ℝ Ω) (r s u v x : ℝ) (a b : Fin n → ℝ) :
    flux Ω (head r (head u a)) (head s (head v b)) 0 x =
      ∫ t in Icc u v, ∫ y in Icc a b, edge Ω 0 x t y := by
  have h := (continuous_iff_continuousAt.mpr fun z => (signed_diff (hd z) 0).continuousAt).comp
    (continuous_insert 0 x)
  dsimp only [Function.comp_def] at h
  rw [flux, cut_zero, cut_zero, integral_head h]
  simp only [signed, Fin.val_zero, pow_zero, one_smul, ins_zero, edge]

theorem flux_one (hd : Differentiable ℝ Ω) (r s u v x : ℝ) (a b : Fin n → ℝ) :
    flux Ω (head r (head u a)) (head s (head v b)) (0 : Fin (n+1)).succ x =
      -(∫ t in Icc r s, ∫ y in Icc a b, edge Ω (0 : Fin (n+1)).succ t x y) := by
  have h := (continuous_iff_continuousAt.mpr fun z =>
    (signed_diff (hd z) (0 : Fin (n+1)).succ).continuousAt).comp
    (continuous_insert (0 : Fin (n+1)).succ x)
  dsimp only [Function.comp_def] at h
  rw [flux, cut_succ, cut_succ, cut_zero, cut_zero, integral_head h]
  simp only [signed, Fin.val_succ, Fin.val_zero, zero_add,
    pow_one, neg_one_smul, ins_succ, ins_zero, edge, integral_neg]

end Stokes
end KneserPoulsen
