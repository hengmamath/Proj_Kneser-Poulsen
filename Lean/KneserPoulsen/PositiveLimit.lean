module

public import KneserPoulsen.LiftJets

/-!
§10.3. Turning normalized convergence into a uniform positive margin

Positivity near a positive scalar matrix follows here from the open cone
at the identity pair and the strict matrix positivity in Lemma 2.3.
-/

@[expose] public section
noncomputable section
open Set Filter NormedSpace InnerProductSpace Matrix 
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

variable {ι : Type} {l : Filter ι} {A B : ι → Matrix (Fin n) (Fin n) ℝ}
    {a d : ι → ℝ} {β : ℝ}

theorem eventually_posDef_scalar (hn : 2 ≤ n) (hp : 0 < β) (hs : ∀ j, (A j).IsSymm)
    (h : Tendsto A l (𝓝 (β • (1 : Matrix (Fin n) (Fin n) ℝ)))) :
    ∀ᶠ j in l, (A j).PosDef := by
  let T : ι → symmetricMatrices n := fun j => ⟨A j, hs j⟩
  have ht : Tendsto T l (𝓝 (β • (identityDirection n).1)) := tendsto_subtype_rng.mpr h
  have hm := scale_interior_Γ le_rfl (unitPair_interior hn) hp
  rw [scalarPair_smul, mul_one, scalarPair] at hm
  have hu := (ht.prodMk_nhds (tendsto_const_nhds (x := β))).eventually (mem_interior_iff_mem_nhds.mp hm)
  exact hu.mono fun j hj =>
    posDef_of_mem_Γ (u := (T j,β)) hn le_rfl hp hj

theorem eventually_posDef_gap (hn : 2 ≤ n) (hb : β < 1)
    (ha : Tendsto a l atTop) (hs : ∀ j, (A j).IsSymm) (ht : ∀ j, (B j).IsSymm)
    (hA : Tendsto (fun j => (a j)⁻¹ • A j) l (𝓝 1)) (hB : Tendsto B l (𝓝 1))
    (hd : Tendsto (fun j => d j / a j) l (𝓝 1)) :
    ∀ᶠ j in l, (A j - (β * d j) • B j).PosDef := by
  have h := hA.sub ((hd.const_mul β).smul hB)
  rw [mul_one, show (1 : Matrix (Fin n) (Fin n) ℝ) - β • 1 = (1-β) • (1 : Matrix (Fin n) (Fin n) ℝ)
    by rw [sub_smul, one_smul]] at h
  have he := eventually_posDef_scalar hn (sub_pos.mpr hb)
    (fun j => ((hs j).smul _).sub ((ht j).smul _)) h
  filter_upwards [ha.eventually (eventually_gt_atTop 0),he] with j hj hp
  have hc := hp.smul hj
  rw [smul_sub, smul_inv_smul₀ hj.ne', smul_smul, show a j * (β * (d j / a j)) = β * d j
    by field_simp] at hc
  exact hc

end RegularSupport
end KneserPoulsen
