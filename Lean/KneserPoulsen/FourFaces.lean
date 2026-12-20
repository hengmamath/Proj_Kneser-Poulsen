module

public import KneserPoulsen.PanelLimit
public import KneserPoulsen.Circulation

/-!
# Zero circulation after integrating the normal line

This step uses the complex-valued Stokes identity and removes the two
end caps. The conversion to a real one-form allows a common nonzero
complex constant, so the orientation convention cancels.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ}

variable {a b : Fin n → ℝ} {r s u v : ℝ}

theorem four_faces (h : NormalLine ζ) (hn : 2 ≤ n) (hab : a ≤ b)
    (hm : Matching (pull ζ) a b) (hrs : r ≤ s) (huv : u ≤ v) :
    (∫ t in Icc u v, fullEdge ζ a b 0 s t) - (∫ t in Icc u v, fullEdge ζ a b 0 r t) =
      (∫ t in Icc r s, fullEdge ζ a b (0 : Fin (n+2)).succ t v) -
      (∫ t in Icc r s, fullEdge ζ a b (0 : Fin (n+2)).succ t u) := by
  have h₁ (x : ℝ) := panel_limit h hn 0 (continuous_const (y := x)) continuous_id a b u v
  have h₂ (x : ℝ) := panel_limit h hn (0 : Fin (n+2)).succ continuous_id
    (continuous_const (y := x)) a b r s
  have he := tendsto_nhds_unique_of_eventuallyEq ((h₁ s).sub (h₁ r))
    (((h₂ v).sub (h₂ u)).sub (cap_vanish h hn a b r s u v)) (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
      exact six_faces h.differentiable h.closed hab hm hrs huv hL)
  simpa only [sub_zero, id_eq] using he

variable {F G : ℝ → ℝ → ℝ}

theorem circulation_of_ordered
    (h : ∀ r s u v : ℝ, r ≤ s → u ≤ v →
      (∫ t in Icc u v, F s t) - (∫ t in Icc u v, F r t) =
        (∫ t in Icc r s, G t v) - (∫ t in Icc r s, G t u)) : Ray.Circulation F G := by
  have hl (r s u v : ℝ) (hrs : r ≤ s) (huv : u ≤ v) :
      (∫ t in u..v, F s t) - (∫ t in u..v, F r t) =
        (∫ t in r..s, G t v) - (∫ t in r..s, G t u) := by
    simpa only [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hrs,
      intervalIntegral.integral_of_le huv] using h r s u v hrs huv
  have hr (r s u v : ℝ) (hrs : r ≤ s) :
      (∫ t in u..v, F s t) - (∫ t in u..v, F r t) =
        (∫ t in r..s, G t v) - (∫ t in r..s, G t u) := by
    rcases le_total u v with huv | huv
    · exact hl r s u v hrs huv
    rw [intervalIntegral.integral_symm v u, intervalIntegral.integral_symm v u]
    linear_combination -hl r s v u hrs huv
  intro r s u v
  rcases le_total r s with hrs | hrs
  · exact hr r s u v hrs
  rw [intervalIntegral.integral_symm s r, intervalIntegral.integral_symm s r]
  linear_combination -hr s r u v hrs

theorem circulation (h : NormalLine ζ) (hn : 2 ≤ n) (hab : a ≤ b)
    (hm : Matching (pull ζ) a b) {c : ℂ} (hc : c ≠ 0)
    (hF : ∀ r u : ℝ, fullEdge ζ a b 0 r u = c * (F r u : ℂ))
    (hG : ∀ r u : ℝ, fullEdge ζ a b (0 : Fin (n+2)).succ r u = c * (G r u : ℂ)) :
    Ray.Circulation F G := by
  apply circulation_of_ordered
  intro r s u v hrs huv
  have he := four_faces h hn hab hm hrs huv
  simp only [hF, hG, integral_const_mul, integral_complex_ofReal, ← mul_sub,
    ← Complex.ofReal_sub] at he
  exact Complex.ofReal_injective (mul_left_cancel₀ hc he)

end Stokes
end KneserPoulsen
