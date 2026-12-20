module

public import KneserPoulsen.AngularChart

/-!
# Boundary cancellation from periodic or collapsed coordinates

At a collapsed face one tangential derivative vanishes. At an identified
pair of faces all tangential derivatives agree. The normal derivative
is irrelevant to both calculations.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

theorem directional {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x)
    (v : E) : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)

theorem basis_shift {i j : Fin n} (h : j ≠ i) (x : Fin n → ℝ) (t : ℝ) :
    (x + t • basisVector j) i = x i := by
  simp [basisVector, h.symm]

theorem insert_shift (x : Fin n → ℝ) (i : Fin (n+1)) (r s : ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i s x =
      Fin.insertNth (α := fun _ => ℝ) i r x + (s-r) • basisVector i := by
  rw [insert_add _ _ s, insert_add _ _ r, add_assoc, ← add_smul]
  simp

variable {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ} {i j : Fin (n+3)}
    {x : Fin (n+3) → ℝ} {r s : ℝ}

theorem signed_periodic (h : Differentiable ℝ ζ)
    (hp : ∀ y : Fin (n+3) → ℝ, y i = r → ζ (y + (s-r) • basisVector i) = ζ y) (hx : x i = r) :
    signed (pull ζ) i (x + (s-r) • basisVector i) = signed (pull ζ) i x := by
  have hd (k : Fin (n+2)) :
      fderiv ℝ ζ (x + (s-r) • basisVector i) (i.removeNth basisVector k) =
        fderiv ℝ ζ x (i.removeNth basisVector k) := by
    have he (t : ℝ) : ζ (x + (s-r) • basisVector i + t • (i.removeNth basisVector k)) =
        ζ (x + t • (i.removeNth basisVector k)) := by
      rw [add_right_comm]
      exact hp _ ((basis_shift (Fin.succAbove_ne i k) x t).trans hx)
    have h₁ := directional (h (x + (s-r) • basisVector i)) (i.removeNth basisVector k)
    simp_rw [he] at h₁
    exact h₁.unique (directional (h x) _)
  simp only [signed, pull_apply, hp _ hx, hd]

theorem signed_collapsed (h : Differentiable ℝ ζ) (hj : j ≠ i)
    (hp : ∀ t : ℝ, ζ (x + t • basisVector j) = ζ x) :
    signed (pull ζ) i x = 0 := by
  have h₁ := directional (h x) (basisVector j)
  simp_rw [hp] at h₁
  have hd := h₁.unique (hasDerivAt_const (0:ℝ) (ζ x))
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
  rw [signed, pull, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.map_coord_zero _ k hd, smul_zero]

end Stokes
end KneserPoulsen
