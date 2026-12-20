module

public import KneserPoulsen.ShellMatrix

/-!
§7.1. Pointwise convergence of the rescaled Euclidean densities.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open Flat
open scoped RealInnerProductSpace

namespace PointCap

open Radial
open scoped ENNReal

open StrictSupport Hyperbolic

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)} {s : C(Sphere n, ℝ)}

open InnerProductSpace
variable {F G : Space (n+1) → ℝ}

open Garding
open scoped Matrix.Norms.L2Operator

theorem curvature_continuous (hu : StrictSupport u) :
    Continuous (fun x : Sphere n => curvature u x.val n) := by
  rw [(FrameSpace.quotient hu).continuous_iff]
  exact (FrameSpace.continuous_second hu).matrix_det.congr fun a =>
    a.D.second_det hu (norm_eq_of_mem_sphere a.x)

theorem polar_density_scale (hu : StrictSupport u) (hp : ‖p‖ < 1)
    (hg : Separated u p) (hn : 2 ≤ n) (s : C(Sphere n, ℝ)) (x : Sphere n) (t r : ℝ)
    {a : ℝ} (ha : 0 < a) :
    let P := hu.model hp hg hn
    let j := P.jet (s + t • P.z) x
    polarDensity u P s (x,t) / r ^ n =
      (volumeFactor u x.val n * P.z x * curvature u x.val n) *
        (massConstant n / jetLength j.1 ^ (2*n+1)) *
          ((matrixForm n (jetPair (P.frame x) j) / a^n) / (r/a)^n) := by
  let P := hu.model hp hg hn
  have he : P.γ x = massConstant n * curvature u x.val n :=
    congrArg (massConstant n * ·) ((hu.basisAt x).second_det hu (norm_eq_of_mem_sphere x))
  dsimp only [polarDensity, SmoothShifts.density, jetDensity]
  rw [he, div_pow, div_div_div_cancel_right₀ (pow_pos ha n).ne']
  ring

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)

theorem offset_density (hs : s ∈ heights u) (x : Sphere n) (v : Space (n+1)) :
    let P := hu.model hp hg hn
    let w := hu.ambientHeight (N u x.val)
    let b := limitJet u x.val (extension u s) (extension u P.z) v
    Tendsto (fun k =>
      polarDensity u P (s + Lift.L k • w) (direction (offset x.val v k),
        ‖offset x.val v k‖ - Lift.L k) / ‖offset x.val v k‖ ^ n) atTop
      (𝓝 ((volumeFactor u x.val n * P.z x * curvature u x.val n) * kernel b)) := by
  let P := hu.model hp hg hn
  let w := hu.ambientHeight (N u x.val)
  let b := limitJet u x.val (extension u s) (extension u P.z) v
  have hh := norm_eq_of_mem_sphere x
  have hd := offset_length hu hh hs (hu.ambient_mem (timeAxis p)) v
  have hq := offset_point x v
  have hw : w ∈ P.smooth := hu.ambient_mem _
  have he := P.shell_polynomial (hu.model_linear hp hg hn) hs hw
    (hu.coordinate_ambient _) (hu.length_continuous hw) (contact_length hu x) hq
    (offset_time hh v) (jetLength b) hd
  have ht := he.div ((offset_norm hh v).pow n) (one_pow n |>.trans_ne one_ne_zero)
  rw [one_pow, div_one] at ht
  have hm := (((hu.volume_continuous.mul P.z.continuous).mul
    (curvature_continuous hu)).tendsto x).comp hq
  have hk := (tendsto_const_nhds (x := massConstant n)).div (hd.pow (2*n+1))
    (pow_pos (jetLength_pos _) _).ne'
  have h := (hm.mul hk).mul ht
  rw [mul_one] at h
  refine h.congr fun k => ?_
  exact (polar_density_scale hu hp hg hn _ _ _ _ (Lift.L_pos k)).symm

theorem shell_limit (hs : s ∈ heights u) (x : Sphere n) {v : Space (n+1)} (hv : 0 < ⟪x.val,v⟫) :
    let P := hu.model hp hg hn
    let w := hu.ambientHeight (N u x.val)
    let b := limitJet u x.val (extension u s) (extension u P.z) v
    Tendsto (fun k => shell u P (s + Lift.L k • w) (Lift.L k) (offset x.val v k)) atTop
      (𝓝 (ENNReal.ofReal ((volumeFactor u x.val n * P.z x * curvature u x.val n) *
        kernel b))) := by
  have h := offset_density hu hp hg hn hs x v
  refine (ENNReal.tendsto_ofReal h).congr' ?_
  filter_upwards [(offset_time (norm_eq_of_mem_sphere x) v).eventually
    (lt_mem_nhds hv)] with k hk
  rw [shell, ite_eq_left (sub_pos.mp hk)]

end PointCap
end KneserPoulsen
