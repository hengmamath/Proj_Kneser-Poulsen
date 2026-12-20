module

public import KneserPoulsen.LorentzForm
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Stokes' theorem for the closed pullback on a rectangular box

Coordinates are numbered from zero. The signs are derived from the
exterior derivative and the outward orientation of opposite faces.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

def basisVector (i : Fin n) : Fin n → ℝ := Pi.single i 1

variable {Ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℂ}

def signed (Ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℂ)
    (i : Fin (n+1)) (x : Fin (n+1) → ℝ) : ℂ :=
  (-1:ℝ)^i.val • Ω x (i.removeNth basisVector)

theorem coeff_diff {x : Fin (n+1) → ℝ} (h : DifferentiableAt ℝ Ω x)
    (i : Fin (n+1)) :
    DifferentiableAt ℝ (fun y => Ω y (i.removeNth basisVector)) x :=
  h.continuousAlternatingMap_apply (g := fun j _ => i.removeNth basisVector j)
    (fun _ => differentiableAt_const _)

theorem signed_diff {x : Fin (n+1) → ℝ} (h : DifferentiableAt ℝ Ω x)
    (i : Fin (n+1)) : DifferentiableAt ℝ (signed Ω i) x :=
  (coeff_diff h i).const_smul ((-1:ℝ)^i.val)

theorem divergence {x : Fin (n+1) → ℝ} (h : DifferentiableAt ℝ Ω x) :
    ∑ i : Fin (n+1), fderiv ℝ (signed Ω i) x (basisVector i) =
      extDeriv Ω x basisVector := by
  rw [extDeriv_apply h]
  apply Finset.sum_congr rfl
  intro i _
  rw [show signed Ω i = ((-1:ℝ)^i.val) • (fun y => Ω y (i.removeNth basisVector)) from rfl,
    fderiv_const_smul (coeff_diff h i), smul_apply]
  simp [Complex.real_smul]

def flux (Ω : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℂ)
    (a b : Fin (n+1) → ℝ) (i : Fin (n+1)) (c : ℝ) : ℂ :=
  ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), signed Ω i (i.insertNth c y)

theorem box {a b : Fin (n+1) → ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ Ω x)
    (hc : ∀ x ∈ Icc a b, extDeriv Ω x = 0) :
    ∑ i : Fin (n+1), (flux Ω a b i (b i) - flux Ω a b i (a i)) = 0 := by
  let f' := fun i => fderiv ℝ (signed Ω i)
  have he : EqOn (fun x => ∑ i : Fin (n+1), f' i x (basisVector i)) (fun _ => (0:ℂ))
      (Icc a b) := by
    intro x hx
    exact (divergence (hd x hx)).trans (by rw [hc x hx]; rfl)
  have hi := (integrableOn_zero (μ := volume)).congr_fun he.symm measurableSet_Icc
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab (signed Ω) f' ∅
    countable_empty (fun i x hx => (signed_diff (hd x hx) i).continuousAt.continuousWithinAt)
    (fun x hx i => (signed_diff (hd x ⟨fun j => (hx.1 j (mem_univ j)).1.le,
      fun j => (hx.1 j (mem_univ j)).2.le⟩) i).hasFDerivAt) hi
  exact h.symm.trans ((setIntegral_congr_fun measurableSet_Icc he).trans (by simp))

theorem pull_box {a b : Fin (n+3) → ℝ} (hab : a ≤ b)
    {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ}
    (hd : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ ζ x)
    (hz : ∀ x ∈ Icc a b, 1+lorentzSquare (ζ x) ≠ 0) :
    ∑ i : Fin (n+3), (flux (pull ζ) a b i (b i) - flux (pull ζ) a b i (a i)) = 0 :=
  box hab (fun x hx => differentiable_pull (hd x hx) (hz x hx))
    (fun x hx => closed_pull (hd x hx) (hz x hx))

end Stokes
end KneserPoulsen
