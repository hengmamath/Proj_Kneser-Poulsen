module

public import KneserPoulsen.WeightedAnnulus

/-!
The actual graph integrand with its radial cutoff. Its support lies in a common shell.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory Metric 
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable {hu : StrictSupport u} {hp : ‖p‖ < 1} {hg : Separated u p} {hn : 2 ≤ n}
    {ε b t d : ℝ} {s k w : C(Sphere n,ℝ)}

namespace GraphFamily

variable (G : GraphFamily hu hp hg hn ε b)

variable {x y z : Space (n+1)}

variable {A B : Space (n+1) →L[ℝ] Space (n+1)}
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

open Annulus WeakJacobian
open scoped NNReal ENNReal

def factor (s : C(Sphere n,ℝ)) (y : Space (n+1)) :=
  weight n ‖G.P s y‖ * volumeFactor u (G.point s y).val n

def integrand (t : ℝ) (s : C(Sphere n,ℝ)) (y : Space (n+1))
    (A : Space (n+1) →L[ℝ] Space (n+1)) :=
  G.factor s y * G.value s y t A

def density (t : ℝ) (s : C(Sphere n,ℝ)) (y : Space (n+1)) :=
  G.integrand t s y (fderiv ℝ (G.P s) y)

theorem factor_nonneg (s : C(Sphere n,ℝ)) (y : Space (n+1)) : 0 ≤ G.factor s y :=
  mul_nonneg (weight_nonneg _ _)
    (hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere (G.point s y)) _).le

theorem factor_pos : 0 < G.factor s y ↔ ‖G.P s y‖ ∈ Ioo 1 2 := by
  have h := hu.volumeFactor_pos (ne_zero_of_mem_unit_sphere (G.point s y)) n
  rw [factor,mul_pos_iff_of_pos_right h,weight_pos]

theorem mem_shell (hs : s ∈ G.domain b) (h : 0 < G.factor s y) : y ∈ shell n := by
  have hh : ‖G.P s y‖ ≤ 2 * ‖y‖ := ((G.proximal hs).strong y).1
  have hk : ‖y‖ ≤ 2 * ‖G.P s y‖ := ((G.proximal hs).strong y).2.1
  obtain ⟨hl,hr⟩ := G.factor_pos.mp h
  constructor <;> linarith

theorem density_support (hs : s ∈ G.domain b) (t : ℝ) :
    Function.support (G.density t s) ⊆ shell n := by
  intro y hy
  exact G.mem_shell hs (lt_of_le_of_ne (G.factor_nonneg _ _)
    (left_ne_zero_of_mul (Function.mem_support.mp hy)).symm)

theorem stable_integrand (t : ℝ) (s : C(Sphere n,ℝ)) (y : Space (n+1)) :
    Stable volume 2 (G.integrand t s y) :=
  (hu.graphCore_stable _ _ _ _ _).smul _

variable {X : Type} [TopologicalSpace X] {S : Set X} {f : X → C(Sphere n,ℝ)}
    {v : X → Space (n+1)} {Z : X → Space (n+1) →L[ℝ] Space (n+1)} {r' : X → ℝ}

theorem joint_point (hf : ContinuousOn f S) (hv : ContinuousOn v S)
    (hm : MapsTo f S (G.domain b)) (hy : ∀ a ∈ S, v a ≠ 0) :
    ContinuousOn (fun a => G.point (f a) (v a)) S := by
  intro a ha
  exact (direction_continuousAt (G.nonzero (hm ha) (hy _ ha))).tendsto.comp
    ((G.joint_P hf hv hm) _ ha).tendsto

theorem joint_slope (hf : ContinuousOn f S) (hv : ContinuousOn v S)
    (hm : MapsTo f S (G.domain b)) (hy : ∀ a ∈ S, v a ≠ 0) :
    ContinuousOn (fun a => G.slope (f a) (v a)) S := by
  have hc := G.joint_P hf hv hm
  exact (hc.norm.inv₀ (fun a ha => norm_ne_zero_iff.mpr
    (G.nonzero (hm ha) (hy _ ha)))).smul ((continuousOn_const (c := G.δ⁻¹)).smul (hv.sub hc))

theorem joint_integrand (hf : ContinuousOn f S) (hv : ContinuousOn v S)
    (hm : MapsTo f S (G.domain b)) (hy : ∀ a ∈ S, v a ≠ 0)
    (ht : ContinuousOn r' S) (hZ : ContinuousOn Z S) :
    ContinuousOn (fun a => G.integrand (r' a) (f a) (v a) (Z a)) S := by
  have hx := G.joint_point hf hv hm hy
  have hr := G.joint_P hf hv hm
  have hl := G.joint_slope hf hv hm hy
  have hs : ContinuousOn (fun a => f a (G.point (f a) (v a))) S := hf.eval hx
  exact (((weight_continuous n).comp_continuousOn hr.norm).mul
    (hu.volume_continuous.comp_continuousOn hx)).mul
      (hu.continuousOn_graphCore G.pos hx
        ((hu.radius_continuous.comp_continuousOn hx).mul hs) hl ht hZ)

end GraphFamily
end StrictSupport
end KneserPoulsen
