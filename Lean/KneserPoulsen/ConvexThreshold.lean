module

public import KneserPoulsen.SliceControl

/-!
Convexity of the threshold after rescaling the lower-order data to an arbitrary radius.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

namespace Frame

variable (D : Frame u θ)

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

variable {a t ε ρ : ℝ} {q : Space (n+1)} {Z : Space (n+1) →L[ℝ] Space (n+1)}
  {C M : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → Space (n+1)}

variable (c d a b : ℝ) (v w : Space (n+1))

theorem sliceGradient_mix :
    sliceGradient θ (c*a+d*b) (c • v+d • w) =
      c • sliceGradient θ a v + d • sliceGradient θ b w := by
  simp only [sliceGradient,inner_add_left,real_inner_smul_left]
  module

theorem sliceFirst_mix :
    D.sliceFirst (c*a+d*b) (c • v+d • w) =
      c • D.sliceFirst a v + d • D.sliceFirst b w := by
  simp only [sliceFirst,sliceGradient_mix,map_add,map_smul]

theorem offset_mix :
    D.offsetMatrix (c*a+d*b) (c • v+d • w) =
      c • D.offsetMatrix a v + d • D.offsetMatrix b w := by
  simp only [offsetMatrix,sliceGradient_mix,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,div_eq_mul_inv]
  module

variable (hu : StrictSupport u) (hh : ‖θ‖ = 1) (hn : 2 ≤ n) (hε : 0 ≤ ε)

include hu hh hn hε in
theorem convex_threshold (hC : C ∈ controls n) (t ρ : ℝ) :
    ConvexOn ℝ univ (fun z : ℝ × Space (n+1) =>
      D.threshold ε t C (z.1/ρ^2) (ρ⁻¹ • z.2)) := by
  refine ⟨convex_univ,?_⟩
  rintro ⟨a,v⟩ - ⟨b,w⟩ - c d hc hd hcd
  have hp := (convex_φ hn (D.frame_unit hu hh) (D.factor_pos hu hh hn) hε hC).2
    (mem_univ (D.sliceFirst (a/ρ^2) (ρ⁻¹ • v))) (mem_univ (D.sliceFirst (b/ρ^2) (ρ⁻¹ • w)))
    hc hd hcd
  have he : ρ⁻¹ • (c • v + d • w) = c • ρ⁻¹ • v + d • ρ⁻¹ • w := by module
  have he' : (c*a+d*b)/ρ^2 = c*(a/ρ^2) + d*(b/ρ^2) := by ring
  simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul,he,he',
    threshold,sliceFirst_mix,offset_mix,PiLp.add_apply,PiLp.smul_apply,Matrix.mul_add,
    Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul] at hp ⊢
  linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ r u θ from Real.sqrt_nonneg _),
    congrArg (fun s => s * t * r u θ) hcd]

end Frame
end StrictSupport
end KneserPoulsen
