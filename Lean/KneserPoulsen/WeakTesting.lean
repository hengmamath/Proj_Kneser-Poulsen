module

public import KneserPoulsen.WeakForm

/-!
The bound on the derivative extends weak convergence to every integrable test.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

namespace WeakJacobian

open scoped NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : ℝ≥0} {f g : E → E}

variable [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
variable {G H : (E →L[ℝ] E) → ℝ} {ψ : E → ℝ}

omit [m.IsAddHaarMeasure] in
theorem test_error {C : ℝ} {w : E → ℝ} (hg : Continuous G) (hf : LipschitzWith K f)
    (hψ : Integrable ψ m) (hw : Integrable w m) (hb : ∀ x, ‖G (fderiv ℝ f x)‖ ≤ C) :
    dist (∫ x, ψ x * G (fderiv ℝ f x) ∂m) (∫ x, w x * G (fderiv ℝ f x) ∂m) ≤
      (∫ x, ‖ψ x - w x‖ ∂m) * C := by
  rw [dist_eq_norm,← integral_sub (test_integrable m hg hf hψ) (test_integrable m hg hf hw),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hψ.sub hw).norm.mul_const C) (.of_forall fun x => ?_)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

variable {m}

theorem Stable.integrals (hg : Stable m K G) {F : ℕ → E → E} (hf : LipschitzWith K f)
    (hF : ∀ i, LipschitzWith K (F i)) (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hψ : Integrable ψ m) :
    Tendsto (fun i => ∫ x, ψ x * G (fderiv ℝ (F i) x) ∂m) atTop
      (𝓝 (∫ x, ψ x * G (fderiv ℝ f x) ∂m)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨C,hC,hb⟩ := uniform_bound hg.1 K
  obtain ⟨w,hs,he,hc,hw⟩ := hψ.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε/4/C by positivity)
  have h : (∫ x, ‖ψ x-w x‖ ∂m) * C ≤ ε/4 := (le_div_iff₀ hC).mp he
  let I := fun (u : E → E) (k : E → ℝ) => ∫ x, k x * G (fderiv ℝ u x) ∂m
  have hh (g : E → E) (h' : LipschitzWith K g) : dist (I g ψ) (I g w) ≤ ε/4 :=
    (test_error m hg.1 h' hψ hw (hb _ h')).trans h
  filter_upwards [Metric.tendsto_nhds.mp (hg.2 hf hF ht w hc hs) _ (half_pos hε)] with i hi
  change dist (I (F i) w) (I f w) < ε/2 at hi
  refine (dist_triangle (I (F i) ψ) (I (F i) w) (I f ψ)).trans_lt ?_
  have he' := dist_triangle (I (F i) w) (I f w) (I f ψ)
  rw [dist_comm (I f w) (I f ψ)] at he'
  linarith [hh f hf,hh _ (hF i)]

end WeakJacobian
end KneserPoulsen
