import Green51QuotientMapRankLayers
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The proportion of binary linear maps onto a fixed quotient tends to one -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Filter Module Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical Topology

noncomputable def ontoCount (d r : ℕ) :=
  (univ.filter (fun f : Hom d r => Function.Surjective f)).card

theorem deficient_cover (d r : ℕ) :
    (univ.filter (fun f : Hom d r => ¬Function.Surjective f))⊆
      (range r).biUnion (fun j => univ.filter (fun f : Hom d r => finrank (ZMod 2) f.range=j)) := by
  intro f hf
  let j := finrank (ZMod 2) f.range
  have ne : f.range≠⊤ := fun h => (mem_filter.mp hf).2 (LinearMap.range_eq_top.mp h)
  have hj : j< r := by
    have h := Submodule.finrank_lt ne
    simpa [j] using h
  exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem deficient_bound (d r : ℕ) :
    2^(r*d)≤ ontoCount d r+r*2^((r-1)*d+r*r) := by
  let Q := fun j => univ.filter (fun f : Hom d r => finrank (ZMod 2) f.range=j)
  have inj (j : ℕ) (hj : j∈range r) : (Q j).card ≤ 2^((r-1)*d+r*r) := by
    have a : j≤ r-1 := by have := mem_range.mp hj;omega
    exact (rank_layer_count d r j).trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (Nat.mul_le_mul_right d a) (Nat.mul_le_mul_left r (mem_range.mp hj).le)))
  have miss := ((card_le_card (deficient_cover d r)).trans card_biUnion_le).trans (sum_le_sum inj)
  have count := card_filter_add_card_filter_not (s:=(univ : Finset (Hom d r))) (fun f => Function.Surjective f)
  simp only [sum_const,card_range,nsmul_eq_mul] at miss
  rw [card_univ,map_count] at count
  rw [←count]
  exact Nat.add_le_add_left miss _

theorem onto_fraction_limit {r : ℕ} (hr : 0< r) :
    Tendsto (fun d => (ontoCount d r:ℝ)/(2:ℝ)^(r*d)) atTop (𝓝 1) := by
  let f := fun d : ℕ => (ontoCount d r:ℝ)/(2:ℝ)^(r*d)
  let C := (r:ℝ)*(2:ℝ)^(r*r)
  have bounds (d : ℕ) : 0≤1-f d ∧ 1-f d≤ C/(2:ℝ)^d := by
    have cap := card_le_card (filter_subset (fun f : Hom d r => Function.Surjective f) univ)
    rw [card_univ,map_count] at cap
    have m : (ontoCount d r:ℝ)≤(2:ℝ)^(r*d) := by exact_mod_cast cap
    have b : (2:ℝ)^(r*d)≤(ontoCount d r:ℝ)+(r:ℝ)*(2:ℝ)^((r-1)*d+r*r) := by exact_mod_cast deficient_bound d r
    have eq : (r-1)*d+d=r*d := by rw [←Nat.succ_mul];congr 1;omega
    have pp : 0<(2:ℝ)^(r*d) := by positivity
    have pd : 0<(2:ℝ)^d := by positivity
    refine ⟨sub_nonneg.mpr ((div_le_one pp).mpr m),?_⟩
    dsimp [f,C]
    rw [le_div_iff₀ pd,sub_mul,one_mul,sub_le_iff_le_add]
    field_simp [pp.ne']
    have h := mul_le_mul_of_nonneg_right b pd.le
    rw [pow_add] at h
    have z : (2:ℝ)^((r-1)*d)*(2:ℝ)^d=(2:ℝ)^(r*d) := by rw [←pow_add,eq]
    nlinarith only [h,congrArg (fun x : ℝ => (r:ℝ)*(2:ℝ)^(r*r)*x) z]
  have vanish : Tendsto (fun d : ℕ => C/(2:ℝ)^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have z := squeeze_zero (fun d => (bounds d).1) (fun d => (bounds d).2) vanish
  simpa [f] using (tendsto_const_nhds (x:=(1:ℝ))).sub z

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.deficient_cover
#print axioms Green51AffineCountConcentration.deficient_bound
#print axioms Green51AffineCountConcentration.onto_fraction_limit
