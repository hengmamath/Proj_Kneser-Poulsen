module

public import KneserPoulsen.FaceLimit

/-!
# Edge integrals on the unbounded normal line

The angular chart and one height parameter stay compact while the
normal variable ranges over the entire real axis.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

namespace Stokes

variable {ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ}

theorem corner_continuous {X : Type*} [TopologicalSpace X] {r u t : X → ℝ}
    {y : X → Fin n → ℝ} (hr : Continuous r) (hu : Continuous u) (ht : Continuous t)
    (hy : Continuous y) : Continuous fun x => corner (r x) (u x) (t x) (y x) :=
  head_continuous hr (head_continuous hu (head_continuous ht hy))

theorem corner_add (r u t : ℝ) (y : Fin n → ℝ) :
    corner r u t y = corner r u 0 y + t • basisVector (axis n) := by
  have h := insert_add (head r (head u y)) (axis n) t
  simpa only [axis, ins_succ, ins_zero, corner] using h

variable {f g : ℝ → ℝ} {a b : Fin n → ℝ} {r s : ℝ}

theorem edge_continuous (h : NormalLine ζ) (i : Fin (n+3)) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z : (ℝ × (Fin n → ℝ)) × ℝ =>
      edge (pull ζ) i (f z.1.1) (g z.1.1) (head z.2 z.1.2)) :=
  (continuous_iff_continuousAt.mpr fun x => (coeff_diff (h.differentiable x) i).continuousAt).comp
    (corner_continuous (hf.comp continuous_fst.fst) (hg.comp continuous_fst.fst)
      continuous_snd continuous_fst.snd)

theorem edge_bound (h : NormalLine ζ) (hn : 2 ≤ n) (i : Fin (n+3)) (hf : Continuous f)
    (hg : Continuous g) (a b : Fin n → ℝ) (r s : ℝ) :
    ∃ C : ℝ, ∀ u ∈ Icc r s, ∀ y ∈ Icc a b, ∀ t : ℝ,
      ‖edge (pull ζ) i (f u) (g u) (head t y)‖ ≤ C * (1+t^2)⁻¹ := by
  have hi : IsCompact (Icc r s ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (fun z : ℝ × (Fin n → ℝ) => corner (f z.1) (g z.1) 0 z.2) :=
    corner_continuous (hf.comp continuous_fst) (hg.comp continuous_fst)
      continuous_const continuous_snd
  obtain ⟨C,_,hC⟩ := h.uniform_coeff hn (hi.image hc) (by
    rintro _ ⟨z,_,rfl⟩; simp only [corner, axis, head_succ, head_zero])
  refine ⟨C, fun u hu y hy t => ?_⟩
  have he := hC _ (mem_image_of_mem _ (show (u,y) ∈ Icc r s ×ˢ Icc a b from ⟨hu,hy⟩)) t i
  dsimp only at he
  rw [← corner_add] at he
  exact he

def fullEdge (ζ : (Fin (n+3) → ℝ) → Fin (n+2) → ℂ) (a b : Fin n → ℝ)
    (i : Fin (n+3)) (r u : ℝ) : ℂ :=
  ∫ y in Icc a b, ∫ t : ℝ, edge (pull ζ) i r u (head t y)

theorem continuous_fixed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Y → ℂ} (h : Continuous F.uncurry) (x : X) : Continuous (F x) :=
  h.comp (show Continuous (fun y : Y => (x,y)) from continuous_const.prodMk continuous_id)

theorem panel_limit (h : NormalLine ζ) (hn : 2 ≤ n) (i : Fin (n+3)) (hf : Continuous f)
    (hg : Continuous g) (a b : Fin n → ℝ) (r s : ℝ) :
    Tendsto (fun L : ℝ => ∫ u in Icc r s, panel (pull ζ) a b L i (f u) (g u)) atTop
      (𝓝 (∫ u in Icc r s, fullEdge ζ a b i (f u) (g u))) := by
  let F := fun (L u : ℝ) (y : Fin n → ℝ) =>
    ∫ t in Icc (-L) L, edge (pull ζ) i (f u) (g u) (head t y)
  have hc (L : ℝ) : Continuous (F L).uncurry :=
    continuous_parametric_integral_of_continuous (edge_continuous h i hf hg) isCompact_Icc
  obtain ⟨C,hC⟩ := edge_bound h hn i hf hg a b r s
  have he (L u : ℝ) : panel (pull ζ) a b L i (f u) (g u) = ∫ y in Icc a b, F L u y := by
    apply integral_head_rev
    exact (continuous_iff_continuousAt.mpr fun x => (coeff_diff (h.differentiable x) i).continuousAt).comp
      (head_continuous continuous_const (head_continuous continuous_const continuous_id))
  have hm (u : ℝ) (hu : u ∈ Icc r s) :
      (∀ L, ‖∫ y in Icc a b, F L u y‖ ≤ C*Real.pi * volume.real (Icc a b)) ∧
      Tendsto (fun L => ∫ y in Icc a b, F L u y) atTop
        (𝓝 (fullEdge ζ a b i (f u) (g u))) := by
    have cont (y : Fin n → ℝ) : Continuous (fun t => edge (pull ζ) i (f u) (g u) (head t y)) := by
      have hh : Continuous (fun t : ℝ => ((u,y),t)) := continuous_const.prodMk continuous_id
      have H := (edge_continuous h i hf hg).comp hh
      dsimp only [Function.comp_def] at H
      exact H
    have hb (y : Fin n → ℝ) (hy : y ∈ Icc a b) := line_limit (cont y) (hC u hu y hy)
    exact limit_compact (μ := volume) (K := Icc a b) isCompact_Icc (F := fun L => F L u)
      (f := fun y => ∫ t : ℝ, edge (pull ζ) i (f u) (g u) (head t y))
      (fun L => continuous_fixed (hc L) u)
      (fun y hy => (hb y hy).1) (fun y hy => (hb y hy).2)
  simp_rw [he]
  exact (limit_compact (μ := volume) (K := Icc r s) isCompact_Icc
    (F := fun L u => ∫ y in Icc a b, F L u y) (f := fun u => fullEdge ζ a b i (f u) (g u)) (fun L =>
    continuous_parametric_integral_of_continuous (hc L) isCompact_Icc)
    (fun u hu => (hm u hu).1) (fun u hu => (hm u hu).2)).2

end Stokes
end KneserPoulsen
