module

public import KneserPoulsen.ChartBoundary

/-!
# Transferring the boundary identifications through a spherical map

The chart can fail to be immersive at the poles. The cancellation
argument only uses its values, not a nonsingular change of variables.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ}

theorem head_shift (x : Fin n → ℝ) (i : Fin n) (u t : ℝ) :
    head u x + t • basisVector i.succ = head u (x + t • basisVector i) := by
  ext j
  cases j using Fin.cases <;> simp [basisVector, Pi.single_apply]

theorem corner_shift (y : Fin n → ℝ) (i : Fin n) (r u t l : ℝ) :
    corner r u t y + l • basisVector i.succ.succ.succ =
      corner r u t (y + l • basisVector i) := by
  simp only [corner, head_shift]

theorem exists_head (x : Fin (n+1) → ℝ) : ∃ r y, x = head r y :=
  ⟨x 0, x ∘ Fin.succ, (Fin.cons_self_tail x).symm⟩

theorem exists_corner (x : Fin (n+3) → ℝ) : ∃ r u t y, x = corner r u t y := by
  obtain ⟨r,y,rfl⟩ := exists_head x
  obtain ⟨u,y,rfl⟩ := exists_head y
  obtain ⟨t,y,rfl⟩ := exists_head y
  exact ⟨r,u,t,y,rfl⟩

def Boundary {X : Type*} (p : (Fin n → ℝ) → X) (a b : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    (∀ y : Fin n → ℝ, y i = a i → p (y + (b i - a i) • basisVector i) = p y) ∨
    (∃ j : Fin n, j ≠ i ∧ ∀ y : Fin n → ℝ, y i = a i ∨ y i = b i → ∀ t : ℝ,
      p (y + t • basisVector j) = p y)

theorem matching_of_boundary {X : Type*} {p : (Fin n → ℝ) → X}
    {a b : Fin n → ℝ} (h : Differentiable ℝ ζ) (hb : Boundary p a b)
    (hv : ∀ r u t : ℝ, ∀ y z, p y = p z → ζ (corner r u t y) = ζ (corner r u t z)) :
    Matching (pull ζ) a b := by
  intro i w
  rcases hb i with hi | ⟨j,hj,hi⟩
  · rw [insert_shift _ _ (a i)]
    apply signed_periodic h _ (Fin.insertNth_apply_same ..)
    intro x hx
    obtain ⟨r,u,t,y,rfl⟩ := exists_corner x
    simp only [corner, head_succ] at hx
    rw [corner_shift]
    exact hv _ _ _ _ _ (hi y hx)
  · have hz (x : Fin (n+3) → ℝ) (hx : x i.succ.succ.succ = a i ∨ x i.succ.succ.succ = b i) :
        signed (pull ζ) i.succ.succ.succ x = 0 := by
      apply signed_collapsed h (j := j.succ.succ.succ) (by simpa using hj)
      obtain ⟨r,u,t,y,rfl⟩ := exists_corner x
      simp only [corner, head_succ] at hx
      intro l
      rw [corner_shift]
      exact hv _ _ _ _ _ (hi y hx l)
    rw [hz _ (Or.inr (Fin.insertNth_apply_same ..)), hz _ (Or.inl (Fin.insertNth_apply_same ..))]

end Stokes
end KneserPoulsen
