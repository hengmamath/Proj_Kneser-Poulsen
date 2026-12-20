module

public import KneserPoulsen.EdgeFrame
public import KneserPoulsen.SmoothVariation

/-!
# Bringing the calculation back to the sphere

The hypotheses here are the coordinate integration rule, the frame
relations for II, and the local components of the map ζ. The finite
and infinite integrals are compared by the preceding Stokes lemmas.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace SmoothShifts

open Stokes SeriesIntegral

variable (P : SmoothShifts n) (m : Measure (Sphere n))

structure AngularChart where
  a : Fin n → ℝ
  b : Fin n → ℝ
  le : a ≤ b
  point : (Fin n → ℝ) → Sphere n
  jacobian : (Fin n → ℝ) → ℝ
  orientation : ℂ
  nonzero : orientation ≠ 0
  integral : ∀ F : Sphere n → ℝ, Continuous F →
    (∫ y in Icc a b, jacobian y * F (point y)) = ∫ p, F p ∂m
  second : Sphere n → Matrix (Fin n) (Fin n) ℝ
  frame : ∀ p, (P.frame p)ᴴ * second p * P.frame p = 1
  weight : ∀ p, P.γ p = massConstant n * (second p).det

namespace AngularChart

variable {P m} (D : P.AngularChart m)

def constant : ℂ := Complex.I * D.orientation * ((moment n 0 / massConstant n : ℝ) : ℂ)

theorem constant_ne : D.constant ≠ 0 := by
  have hn : 0 < n := by have := P.dimension; omega
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero D.nonzero)
    (Complex.ofReal_ne_zero.mpr (div_pos (moment_zero_pos _) (massConstant_pos hn)).ne')

def Represents (ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ) (i : Fin (n+3))
    (r u : ℝ) (s k : C(Sphere n, ℝ)) : Prop :=
  ∀ y ∈ Icc D.a D.b,
    EdgeData ζ i r u y (D.second (D.point y)) (P.jet s (D.point y)) (k (D.point y))
      (D.orientation * D.jacobian y)

theorem fullEdge_eq {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ} {i : Fin (n+3)}
    {r u : ℝ} {s k : C(Sphere n, ℝ)} (hs : s ∈ P.smooth) (h : D.Represents ζ i r u s k) :
    fullEdge ζ D.a D.b i r u = D.constant * (P.oneForm m s k : ℂ) := by
  have hn : 0 < n := by have := P.dimension; omega
  have he := D.integral _ (k.continuous.mul (P.continuous_density _ hs))
  simp only [Pi.mul_apply] at he
  rw [oneForm, ← he, ← integral_complex_ofReal, ← integral_const_mul, fullEdge]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  rw [(h y hy).integral hn (D.frame _), constant, D.weight]
  push_cast
  ring

/-- Pointwise and boundary data required of the smooth geometric map
on rectangles. No vanishing of circulation or variation formula is assumed. -/
def Rectangles : Prop :=
  ∀ s ∈ P.smooth, ∀ k ∈ P.smooth, ∀ w ∈ P.smooth,
    ∃ ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ, NormalLine ζ ∧ Matching (pull ζ) D.a D.b ∧
      ∀ r u : ℝ, D.Represents ζ 0 r u (s + r • k + u • w) w ∧
      D.Represents ζ (0 : Fin (n+2)).succ r u (s + r • k + u • w) k

theorem closed (h : P.LinearHeights) (hr : D.Rectangles) : P.ClosedForm m := by
  intro s hs k hk w hw
  obtain ⟨ζ, hζ, hm, hd⟩ := hr s hs k hk w hw
  have hi (r u : ℝ) : s + r • k + u • w ∈ P.smooth := h.line _ (h.line _ hs _ hk _) _ hw _
  exact Stokes.circulation hζ P.dimension D.le hm D.constant_ne
    (fun r u => D.fullEdge_eq (hi r u) (hd r u).1)
    (fun r u => D.fullEdge_eq (hi r u) (hd r u).2)

theorem firstVariation [IsFiniteMeasure m] (h : P.LinearHeights) (hr : D.Rectangles) :
    P.FirstVariation m :=
  P.firstVariation_of_closed m h (D.closed h hr)

end AngularChart
end SmoothShifts
end KneserPoulsen
