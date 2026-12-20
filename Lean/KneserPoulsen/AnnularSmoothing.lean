module

public import KneserPoulsen.UniformTransfer

/-!
§6. A single mollifier transfers all almost-everywhere controls to the sphere with arbitrary positive loss.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric Matrix
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t₀ t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

variable {K η : ℝ} (hu : StrictSupport u) {s : C(Sphere n,ℝ)}

include hu in
theorem continuous_liftTwo (s : C(Sphere n,ℝ)) : Continuous (liftTwo u s) :=
  by
    have h := (liftTwo_continuous hu).comp
      ((continuous_const (y := s)).prodMk (continuous_id (X := Space (n+1))))
    simpa only [Function.comp_def,Function.uncurry_apply_pair,id_eq] using h

theorem near_shell (hρ : ρ ∈ Ioo (1:ℝ) 2) (x : Sphere n) {z : Space (n+1)}
    (h : dist z (ρ • x.val) < min (ρ-1) (2-ρ)) : ‖z‖ ∈ Ioo (1:ℝ) 2 := by
  have hn : ‖ρ • x.val‖ = ρ := by
    rw [norm_smul,norm_eq_of_mem_sphere x,Real.norm_of_nonneg (zero_le_one.trans hρ.1.le),mul_one]
  have h' := (abs_norm_sub_norm_le z (ρ • x.val)).trans_lt h
  rw [hn,lt_min_iff,_root_.abs_lt,_root_.abs_lt] at h'
  constructor <;> linarith

include hu in
theorem annular_smoothing (hn : 2 ≤ n) (hε : 0 ≤ ε) (hs : AnnularControl u s ε t₀ K)
    (ht : t₀ < t) (hρ : ρ ∈ Ioo (1:ℝ) 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η, η ≤ δ → ∀ φ : RadialKernel (Space (n+1)) η, ∀ F : FrameSpace u,
      let H := LinearTest.smooth φ (liftTwo u s)
      let x := ρ • F.x.val
      relaxJet (F.D.sliceJet (H x / ρ^2) (ρ⁻¹ • gradient H x) (fderiv ℝ (gradient H) x)) t ∈
        admissibleJets F.D.frame (massConstant n * F.D.second.det) ε := by
  have hp := zero_lt_one.trans hρ.1
  let R := max (‖s‖*2^2) (K*2)
  obtain ⟨δ,hδ,hδ'⟩ := FrameSpace.uniform_transfer hu hn hε ht hp R
  refine ⟨min δ (min (ρ-1) (2-ρ)),
    lt_min hδ (lt_min (sub_pos.mpr hρ.1) (sub_pos.mpr hρ.2)),?_⟩
  intro η hη φ F
  let H := LinearTest.smooth φ (liftTwo u s)
  let x := ρ • F.x.val
  have hc := hu.continuous_liftTwo s
  have hh := norm_eq_of_mem_sphere F.x
  have hZ := symmetric_hessian ((LinearTest.smooth_contDiff φ hc).contDiffAt (x := x))
  apply (F.D.slice_control hu hh hn hε hZ).mpr
  intro C hC
  rw [F.D.control_directions hC]
  refine LinearTest.smoothing_convex φ hc hs.lower
    (F.D.convex_threshold hu hh hn hε hC t ρ) (F.D.controlVectors (CFC.sqrt C)) ?_
  filter_upwards [hs.almost] with z hz hd
  have h₁ := hd.trans_le hη
  have h₂ := near_shell hρ F.x (lt_min_iff.mp h₁).2
  obtain ⟨q,Z,hq,hl,hz',hsym,ha⟩ := hz h₂
  have hv : |liftTwo u s z| ≤ R := (liftTwo_bound u s z).trans <|
    le_max_of_le_left <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂.2.le 2)
      (norm_nonneg _)
  have hq' : ‖q‖ ≤ R := hq.trans <| le_max_of_le_right <|
    mul_le_mul_of_nonneg_left h₂.2.le hs.lower.1.le
  have he := hδ' F C hC _ _ z hv hq' (lt_min_iff.mp h₁).1
  exact ⟨q,Z,hl,FrameSpace.compares_lower he hu hn hε (norm_pos_iff.mp (zero_lt_one.trans h₂.1))
    hz' hsym ha⟩

end StrictSupport
end KneserPoulsen
