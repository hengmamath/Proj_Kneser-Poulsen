module

public import KneserPoulsen.StrictDensity

/-!
§6.3. Rigidity when the limiting density of an interior mixture is minimal.
-/

@[expose] public section
noncomputable section
open Polynomial Set Filter
open scoped Polynomial Topology ContDiff Matrix.Norms.L2Operator

namespace KneserPoulsen

open Garding Matrix

variable {n : ℕ} {γ ε d t : ℝ}


variable {B : Matrix (Fin n) (Fin n) ℝ} {u v : HeightJet n} {a b : ℝ}

theorem densityFloor_mix (hn : 2 ≤ n) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (hu : u ∈ admissibleJets B γ ε) (hv : v ∈ admissibleJets B γ ε)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    densityFloor n γ ε (a*jetLength u.1+b*jetLength v.1) (jetLength (a • u.1+b • v.1)) ≤
      jetDensity B γ (a • u+b • v) := by
  have hd := (jetLength_strictConvex n).convexOn.2 (mem_univ u.1) (mem_univ v.1) ha.le hb.le hab
  simp only [smul_eq_mul] at hd
  refine densityFloor_le (u := a • u + b • v) hn hγ
    ((jetLength_one_le (a • u.1 + b • v.1)).trans hd) ?_ ?_
  · simpa only [Prod.fst_add,Prod.smul_fst] using hd
  have hw := convex_admissiblePairs (n := n) (by omega) (div_nonneg hε hγ.le)
    (x := jetPair B u) (y := jetPair B v) hu hv ha.le hb.le hab
  rw [map_add,map_smul,map_smul]
  simpa only [jetPair,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] using hw

theorem density_limit_rigid (hn : 2 ≤ n) (hγ : 0 < γ) (hε : 0 ≤ ε)
    {f g : ℕ → HeightJet n} (hf : ∀ i, f i ∈ admissibleJets B γ ε)
    (hg : ∀ i, g i ∈ admissibleJets B γ ε)
    {x y : FirstJet n} (hfx : Tendsto (fun i => (f i).1) atTop (𝓝 x))
    (hgy : Tendsto (fun i => (g i).1) atTop (𝓝 y))
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (hlim : Tendsto (fun i => jetDensity B γ (a • f i + b • g i)) atTop (𝓝 ε)) :
    x = y := by
  by_contra hne
  have he : jetLength (a • x + b • y) < a*jetLength x+b*jetLength y :=
    (jetLength_strictConvex n).2 (mem_univ _) (mem_univ _) hne ha hb hab
  have ht := jetLength_pos (a • x + b • y)
  have hc := jetLength_continuous n
  have h₁ := (((hc.tendsto x).comp hfx).const_mul a).add
    (((hc.tendsto y).comp hgy).const_mul b)
  have h₂ := (hc.tendsto _).comp ((hfx.const_smul a).add (hgy.const_smul b))
  have hd := (densityFloor_continuous n γ ε (ht.trans he) ht).tendsto.comp (h₁.prodMk_nhds h₂)
  exact (densityFloor_strict hn hγ hε ht he).not_ge (le_of_tendsto_of_tendsto hd hlim
    (Eventually.of_forall fun i => densityFloor_mix hn hγ hε (hf i) (hg i) ha hb hab))

end KneserPoulsen
