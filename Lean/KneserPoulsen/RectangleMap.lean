module

public import KneserPoulsen.MatchingFaces

/-!
# The explicit complex map on a rectangle of heights

S, K and W are the ambient lifts of the initial height and its two
directions. The last term is the imaginary multiple of the normal.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {S K W N : (Fin n → ℝ) → Fin (n+2) → ℂ}

def angles (x : Fin (n+3) → ℝ) : Fin n → ℝ := fun i => x i.succ.succ.succ

@[simp] theorem angles_corner (r u t : ℝ) (y : Fin n → ℝ) :
    angles (corner r u t y) = y := by
  ext i
  simp only [angles, corner, head_succ]

def rectangle (S K W N : (Fin n → ℝ) → Fin (n+2) → ℂ) (x : Fin (n+3) → ℝ) :
    Fin (n+2) → ℂ :=
  S (angles x) + x 0 • K (angles x) + x (0 : Fin (n+2)).succ • W (angles x) +
    x (axis n) • (Complex.I • N (angles x))

theorem rectangle_apply (S K W N : (Fin n → ℝ) → Fin (n+2) → ℂ)
    (r u t : ℝ) (y : Fin n → ℝ) :
    rectangle S K W N (corner r u t y) =
      S y + r • K y + u • W y + t • (Complex.I • N y) := by
  simp only [rectangle, angles_corner, axis]
  simp only [corner, head_zero, head_succ]

theorem angles_smooth : ContDiff ℝ ∞ (angles (n := n)) :=
  contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _

theorem rectangle_smooth (hS : ContDiff ℝ ∞ S) (hK : ContDiff ℝ ∞ K)
    (hW : ContDiff ℝ ∞ W) (hN : ContDiff ℝ ∞ N) :
    ContDiff ℝ ∞ (rectangle S K W N) := by
  have h (i : Fin (n+3)) : ContDiff ℝ ∞ (fun x : Fin (n+3) → ℝ => x i) :=
    contDiff_apply ℝ _ i
  exact (((hS.comp angles_smooth).add ((h 0).smul (hK.comp angles_smooth))).add
    ((h _).smul (hW.comp angles_smooth))).add
      ((h _).smul ((hN.comp angles_smooth).const_smul Complex.I))

theorem head_add_zero (r t : ℝ) (y : Fin n → ℝ) :
    head r y + t • basisVector 0 = head (r+t) y := by
  ext i
  cases i using Fin.cases <;> simp [basisVector]

theorem shift_first (r u t l : ℝ) (y : Fin n → ℝ) :
    corner r u t y + l • basisVector 0 = corner (r+l) u t y :=
  head_add_zero _ _ _

theorem shift_second (r u t l : ℝ) (y : Fin n → ℝ) :
    corner r u t y + l • basisVector (0 : Fin (n+2)).succ = corner r (u+l) t y := by
  rw [corner, head_shift, head_add_zero, corner]

theorem shift_third (r u t l : ℝ) (y : Fin n → ℝ) :
    corner r u t y + l • basisVector (axis n) = corner r u (t+l) y := by
  rw [corner, axis, head_shift, head_shift, head_add_zero, corner]

theorem rectangle_line (hS : ContDiff ℝ ∞ S) (hK : ContDiff ℝ ∞ K)
    (hW : ContDiff ℝ ∞ W) (hN : ContDiff ℝ ∞ N)
    (hl : ∀ (r u t : ℝ) (y : Fin n → ℝ),
      1+t^2 ≤ ‖1+lorentzSquare (rectangle S K W N (corner r u t y))‖) :
    NormalLine (rectangle S K W N) where
  smooth := rectangle_smooth hS hK hW hN
  affine := by
    refine ⟨fun x => Complex.I • N (angles x),
      (hN.comp angles_smooth).const_smul _, ?_⟩
    intro x l
    obtain ⟨r,u,t,y,rfl⟩ := exists_corner x
    simp only [shift_third, rectangle_apply, angles_corner, add_smul, add_assoc]
  lower := by
    intro x
    obtain ⟨r,u,t,y,rfl⟩ := exists_corner x
    rw [axis, corner, head_succ, head_succ, head_zero]
    exact hl r u t y

end Stokes
end KneserPoulsen
