module

public import KneserPoulsen.ResidualMeasure
public import KneserPoulsen.ControlMargin

/-!
§6.3. Strict approximation in the same density class.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}


theorem strictJets_mix {B : Matrix (Fin n) (Fin n) ℝ} {u v : HeightJet n}
    (hn : 2 ≤ n) (hB : IsUnit B) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : u ∈ admissibleJets B γ ε) (hv : v ∈ strictJets B γ ε)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a+b = 1) :
    a • u + b • v ∈ strictJets B γ ε := by
  obtain ⟨η,hη,he⟩ := strictJets_subtract (x := v.1) (H := v.2) hv
  have hc := convex_admissibleJets hn hγ hε hu he ha hb.le hab
  have hh := strictJets_shift (x := a • u.1 + b • v.1)
    (H := a • u.2 + b • (v.2 - η • (identityDirection n).1)) hn hB hγ hε hc (mul_pos hb hη)
  rw [smul_sub,← mul_smul,← add_sub_assoc,sub_add_cancel] at hh
  exact hh

namespace SmoothShifts

variable (P : SmoothShifts n) {s w : C(Sphere n, ℝ)}
variable (hl : P.LinearHeights) (hB : ∀ x, IsUnit (P.frame x))

include hl hB

theorem strictClass_mix (hε : 0 ≤ ε) (hs : s ∈ P.smoothClass ε) (hw : w ∈ P.strictClass ε)
    (ht : t ∈ Ioc (0:ℝ) 1) : s + t • (w-s) ∈ P.strictClass ε := by
  obtain ⟨hf,he⟩ := P.affine_of_linear hl _ hs.1 _ hw.1 _ (Ioc_subset_Icc_self ht)
  refine ⟨hf,fun x => ?_⟩
  rw [he]
  exact strictJets_mix P.dimension (hB x) (P.factor x) hε (hs.2 x) (hw.2 x)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem closure_strictClass (hε : 0 ≤ ε) (he : ε < P.minDensity P.z) :
    closure (P.strictClass ε) = P.closedClass ε := by
  refine Subset.antisymm (closure_mono (P.strictClass_subset ε))
    (closure_minimal ?_ isClosed_closure)
  intro f hf
  have ht : Tendsto (fun t : ℝ => f+t • (P.z-f)) (𝓝[>] 0) (𝓝 f) := by
    have hc : Continuous (fun t : ℝ => f+t • (P.z-f)) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  exact mem_closure_of_tendsto ht (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun _ ht =>
    P.strictClass_mix hl hB hε hf (P.strictClass_of_lt P.z_strict hε he) ht)

end SmoothShifts
end KneserPoulsen
