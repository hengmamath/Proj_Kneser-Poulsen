module

public import KneserPoulsen.ScaledIntegral

/-!
§10.4. The local decay estimate for either height
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

open StrictSupport

namespace RegularSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

open Filter
open scoped Filter

open scoped MatrixOrder Matrix.Norms.L2Operator
open Garding

theorem primitive_jet (hu : StrictSupport u) (p : Space (n+1)) {s : C(Sphere n, ℝ)}
    (hs : s ∈ heights u) (x : Sphere n) :
    hu.primitive p s x = ∫ t in Ioi (0 : ℝ), z u (timeAxis p) x.val *
      jetDensity (hu.basisAt x).frame (massConstant n * (hu.basisAt x).second.det)
        ((hu.basisAt x).jet (extension u s) + t • (hu.basisAt x).jet (ambient u (timeAxis p))) := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [density, extension_line, hu.extension_ambient]
  rw [(hu.basisAt x).jet_line hs (hu.ambient_smooth _) (ne_zero_of_mem_unit_sphere x) hu]

private theorem volume_bound {a r v A C t : ℝ} (ha : 0 < a) (hr : 0 < r) (hv : 0 ≤ v)
    (hA : 0 < A) (ht : ‖a^n * t‖ ≤ C) (h : r^n * v ≤ 2) :
    |A * (v*t)| ≤ (2*A*C) / (r*a)^n := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)] at ht
  rw [abs_mul, abs_of_pos hA, abs_mul, abs_of_nonneg hv, le_div_iff₀ (by positivity), mul_pow]
  calc
    _ = (r^n*v) * A * (a^n * |t|) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h hA.le) ht (by positivity) (by positivity)

variable (hu : RegularSupport u)

theorem cost_decay (hn : 0 < n) (p : Space (n+1)) {a : ℕ × Sphere n → ℝ}
    {s : ℕ → C(Sphere n, ℝ)} (hs : ∀ k, s k ∈ heights (shrunk u k)) (ha : Tendsto a (modified u) atTop)
    (he : Tendsto (fun j => (a j)⁻¹ • (hu.frameAt j).jet (extension (shrunk u j.1) (s j.1)))
      (modified u) (𝓝 (EuclideanSpace.single 0 1, 0))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in modified u,
      |(hu.strict_shrunk j.1).roundCost p (s j.1) j.2| ≤
        C / (r (shrunk u j.1) j.2.val * a j) ^ n := by
  have hc := hu.modified_det.const_mul (massConstant n)
  rw [mul_one] at hc
  have hU := hu.modified_frame.prodMk_nhds (hc.prodMk_nhds
    (ha.inv_tendsto_atTop.prodMk_nhds he))
  have hV := hu.modified_frame.prodMk_nhds (hc.prodMk_nhds
    ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds (hu.modified_ambient_jet (timeAxis p))))
  have hp : (EuclideanSpace.single (0 : Fin (n+1)) (1:ℝ)) ≠ 0 :=
    norm_ne_zero_iff.mp (by simp)
  obtain ⟨C,hC,h⟩ := Ray.eventual_integral_bound
    (U := fun j => (hu.frameAt j).jet (extension (shrunk u j.1) (s j.1)))
    (V := fun j => (hu.frameAt j).jet (ambient (shrunk u j.1) (timeAxis p)))
    (q := (1,massConstant n,0,EuclideanSpace.single 0 1,0))
    hn ha (hu.modified_z (timeAxis p)) hp hU hV
  have hA := area_univ_pos n
  refine ⟨2*(area n).real univ*C, by positivity, ?_⟩
  filter_upwards [ha.eventually (eventually_gt_atTop 0),h,
    hu.modified_volume.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with j hj ht hv
  have hx := ne_zero_of_mem_unit_sphere j.2
  rw [roundCost, primitive_jet _ _ (hs _)]
  exact volume_bound hj ((hu.strict_shrunk j.1).r_pos hx)
    ((hu.strict_shrunk j.1).volumeFactor_pos hx _).le hA ht hv.le

end RegularSupport
end KneserPoulsen
