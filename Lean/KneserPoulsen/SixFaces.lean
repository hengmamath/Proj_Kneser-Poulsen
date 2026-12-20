module

public import KneserPoulsen.HeightFaces

/-!
# The six non-cancelling faces of the parameter box

The last n angular coordinates are allowed to have periodic boundary
values or to collapse at the poles. Both give matching signed faces.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

def corner (r u t : ℝ) (x : Fin n → ℝ) := head r (head u (head t x))

variable {Ω : (Fin (n+3) → ℝ) → (Fin (n+3) → ℝ) [⋀^Fin (n+2)]→L[ℝ] ℂ}
    {a b : Fin n → ℝ} {r s u v L : ℝ}

def Matching (Ω : (Fin (n+3) → ℝ) → (Fin (n+3) → ℝ) [⋀^Fin (n+2)]→L[ℝ] ℂ)
    (a b : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (y : Fin (n+2) → ℝ),
    signed Ω i.succ.succ.succ (i.succ.succ.succ.insertNth (b i) y) =
      signed Ω i.succ.succ.succ (i.succ.succ.succ.insertNth (a i) y)

def cap (Ω : (Fin (n+3) → ℝ) → (Fin (n+3) → ℝ) [⋀^Fin (n+2)]→L[ℝ] ℂ)
    (a b : Fin n → ℝ) (r s u v t : ℝ) : ℂ :=
  ∫ y in Icc (head r (head u a)) (head s (head v b)),
    signed Ω (0 : Fin (n+1)).succ.succ ((0 : Fin (n+1)).succ.succ.insertNth t y)

def panel (Ω : (Fin (n+3) → ℝ) → (Fin (n+3) → ℝ) [⋀^Fin (n+2)]→L[ℝ] ℂ)
    (a b : Fin n → ℝ) (L : ℝ) (i : Fin (n+3)) (r u : ℝ) : ℂ :=
  ∫ y in Icc (head (-L) a) (head L b), edge Ω i r u y

theorem flux_two (Ω : (Fin (n+3) → ℝ) → (Fin (n+3) → ℝ) [⋀^Fin (n+2)]→L[ℝ] ℂ)
    (a b : Fin n → ℝ) (r s u v L t : ℝ) :
    flux Ω (corner r u (-L) a) (corner s v L b) (0 : Fin (n+1)).succ.succ t =
      cap Ω a b r s u v t := by
  rw [flux, corner, corner, cut_succ, cut_succ, cut_succ, cut_succ, cut_zero, cut_zero, cap]

theorem angular_cancel (h : Matching Ω a b) (r s u v L : ℝ) (i : Fin n) :
    flux Ω (corner r u (-L) a) (corner s v L b) i.succ.succ.succ
      (corner s v L b i.succ.succ.succ) -
    flux Ω (corner r u (-L) a) (corner s v L b) i.succ.succ.succ
      (corner r u (-L) a i.succ.succ.succ) = 0 := by
  simp only [flux, corner, head_succ, h i, sub_self]

theorem six_faces (hd : Differentiable ℝ Ω) (hc : ∀ x, extDeriv Ω x = 0)
    (hab : a ≤ b) (hm : Matching Ω a b) (hrs : r ≤ s) (huv : u ≤ v) (hL : 0 ≤ L) :
    (∫ t in Icc u v, panel Ω a b L 0 s t) - (∫ t in Icc u v, panel Ω a b L 0 r t) =
      (∫ t in Icc r s, panel Ω a b L (0 : Fin (n+2)).succ t v) -
      (∫ t in Icc r s, panel Ω a b L (0 : Fin (n+2)).succ t u) -
      (cap Ω a b r s u v L - cap Ω a b r s u v (-L)) := by
  have hle : corner r u (-L) a ≤ corner s v L b := by
    simp only [corner, head_le]
    exact ⟨hrs, huv, neg_le_self hL, hab⟩
  have he := box hle (fun x _ => hd x) (fun x _ => hc x)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at he
  simp only [angular_cancel hm, Finset.sum_const_zero, flux_two] at he
  simp only [corner, head_zero, head_succ, flux_zero hd, flux_one hd, add_zero] at he
  unfold panel
  linear_combination he

end Stokes
end KneserPoulsen
