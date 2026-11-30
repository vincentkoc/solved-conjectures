import Green3FinitePrefixEnvelope
import Green3CompactGeometricMesh
import Green3ComponentMeshCounts
import Green3PeriodThreeVolume

/-! # The sharp measure bound for a prescribed number of product-free intervals -/

namespace Green3FiniteComponents

open Set Finset Filter MeasureTheory Green3OpenProductIntervals Green3FinitePrefixEnvelope
open scoped Topology

theorem fixed_top {k : ℕ} (l h : Fin k → ℝ) {A : Set ℝ} {d : ℝ}
    (union : A=⋃ i,Set.Ioo (l i) (h i)) (sub : A⊆Icc 0 1) (top : IsLUB A d)
    (free : ProductFree A) : volume A ≤ ENNReal.ofReal (profile k d) := by
  classical
  have op : IsOpen A := union ▸ isOpen_iUnion (fun _ => isOpen_Ioo)
  by_contra! bad
  obtain ⟨c,lo,hi⟩ := exists_between bad
  obtain ⟨K,hKA,hK,hvol⟩ := op.measurableSet.exists_lt_isCompact hi
  have nearby : ∀ᶠ t in 𝓝 d, ENNReal.ofReal (profile k t)<c :=
    ((ENNReal.continuous_ofReal.comp (continuous_profile k)).continuousAt :
      ContinuousAt _ d).tendsto.eventually_lt_const lo
  obtain ⟨ε,hε,close⟩ := Metric.eventually_nhds_iff.mp nearby
  obtain ⟨x,hx,lt⟩ : ∃ x∈A,d-ε<x := by
    by_contra! no
    have := top.2 no
    linarith
  let B := insert x K
  have hB : IsCompact B := hK.insert x
  have sB : B⊆A := Set.insert_subset hx hKA
  obtain ⟨q,hq,one,T,cover,inside,sep,mass⟩ :=
    Green3CompactGeometricMesh.mesh op sub free hB ⟨x,Set.mem_insert ..⟩ sB
  obtain ⟨j,hj,above⟩ := cover x (Set.mem_insert ..)
  have ne : T.Nonempty := ⟨j,hj⟩
  let a := T.min' ne
  have ha : a∈T := T.min'_mem ne
  have low (i) (hi : i∈T) : a ≤ i := T.min'_le i hi
  have edge := inside a ha
  have count := Green3ComponentMeshCounts.count l h union free hq one.le edge T inside
  have bound := mesh_bound ha low sep count hq one
  have left := above.trans (pow_le_pow_of_le_one hq.le one.le (low j hj))
  have right := top.1 edge
  have dist : dist (q^a) d < ε := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  have contra := (mass.trans (ENNReal.ofReal_le_ofReal bound)).trans_lt (close dist)
  exact (not_lt_of_ge ((measure_mono (Set.subset_insert x K)).trans contra.le)) hvol

theorem attains {k : ℕ} (hk : 0<k) {d : ℝ} (hd : 0<d) (h1 : d<1) :
    ∃ (l h : Fin k → ℝ) (A : Set ℝ), A=(⋃ i,Set.Ioo (l i) (h i)) ∧
      A⊆Icc 0 1 ∧ IsOpen A ∧ IsLUB A d ∧ ProductFree A ∧ volume A=ENNReal.ofReal (profile k d) := by
  refine ⟨fun i => d^(3*i.val+2),fun i => d^(3*i.val+1),Green3TruncatedPeriodThree.comb d k,
    ?_,Green3PeriodThreeVolume.bounds hd h1 k,Green3PeriodThreeVolume.isOpen_comb d k,
    Green3PeriodThreeVolume.top hd h1 hk,Green3TruncatedPeriodThree.free hd h1 k,
    Green3PeriodThreeVolume.value hd h1 k⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨j,mem_range.mp hj⟩,mem⟩
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨j.val,mem_range.mpr j.isLt,hj⟩

end Green3FiniteComponents

#print axioms Green3FiniteComponents.fixed_top
#print axioms Green3FiniteComponents.attains
