module

public import KneserPoulsen.LocalStrict

/-!
§6.2. The relaxed closure admits a local lift at a strictly admissible test.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace MeasureTheory
open scoped Topology ContDiff

namespace KneserPoulsen

variable {n : ℕ}

open scoped RealInnerProductSpace

open Hyperbolic Radial Flat

namespace StrictSupport

variable {u : Space (n+1) → ℝ} {p θ : Space (n+1)}

variable (hu : StrictSupport u) (hp : ‖p‖ < 1) (hg : Separated u p) (hn : 2 ≤ n)
  {s : C(Sphere n, ℝ)}


open scoped Matrix.Norms.L2Operator
open Garding
open Metric

variable {q w k v : C(Sphere n,ℝ)} {ε t d δ c : ℝ} {x : Sphere n}

theorem allows_patch (hε : 0 ≤ ε)
    (hbar : ∃ r < t, ((hu.model hp hg hn).relaxedClass ε r).Nonempty)
    (hs : s ∈ (hu.model hp hg hn).relaxedClass ε t) (hq : q ∈ heights u)
    (ha : let M := hu.model hp hg hn
      relaxJet (M.jet q x) t ∈ strictJets (M.frame x) (M.γ x) ε) :
    AllowsPatch ((hu.model hp hg hn).relaxedClass ε t) s x q := by
  let k : C(Sphere n,ℝ) := ⟨fun z => -(dist z x ^ 2),
    ((continuous_id.dist continuous_const).pow 2).neg⟩
  have hk : k ∈ heights u := by
    apply hu.smooth_restriction (f := fun z => -(‖z - x.val‖ ^ 2))
    · exact fun _ => ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).neg
    intro z
    change -(dist z x ^ 2) = _
    rw [Subtype.dist_eq,dist_eq_norm]
  have hv : (1 : C(Sphere n,ℝ)) ∈ heights u :=
    hu.smooth_restriction (f := fun _ => 1) (fun _ => contDiffAt_const) (fun _ => rfl)
  have h := hu.strict_near hp hg hn hε hq hk hv ha
  rw [nhds_prod_eq,nhds_prod_eq] at h
  obtain ⟨C,hC,T,hT,ha'⟩ := mem_prod_iff.mp h
  obtain ⟨E,hE,U,hU,hsub⟩ := mem_prod_iff.mp hT
  obtain ⟨ρ,hρ,hU'⟩ := nhds_basis_closedBall.mem_iff.mp hU
  filter_upwards [mem_nhdsWithin_of_mem_nhds hC] with c hc
  filter_upwards [Ioc_mem_nhdsGT hρ] with r hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds hE] with δ hδ
  intro hb w hi ho
  have hj (z) : (q + c • k + δ • (1 : C(Sphere n,ℝ))) z = KneserPoulsen.raised q x c δ z := by
    change q z + c * -(dist z x ^ 2) + δ * 1 = _
    rw [KneserPoulsen.raised,mul_neg,sub_eq_add_neg,mul_one]
  refine hu.local_maximum hp hg hn hε hbar hs
    (heights_line (heights_line hq hk c) hv δ) (x := x) (r := r) ?_ ?_ ?_ ho
  · intro z hz
    have hz' := hU' (closedBall_subset_closedBall hr.2 hz)
    have hz₁ : (δ,z) ∈ E ×ˢ U := ⟨hδ,hz'⟩
    have hz₂ : (c,δ,z) ∈ C ×ˢ T := ⟨hc,hsub hz₁⟩
    have hz₃ := ha' hz₂
    exact strictJets_subset _ _ _ hz₃
  · exact fun z hz => (hj z).trans_lt (hb z hz)
  · exact fun z hz => (hi z hz).trans (by rw [hj])

end StrictSupport
end KneserPoulsen
