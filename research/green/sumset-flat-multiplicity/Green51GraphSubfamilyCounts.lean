import Green51FlatAvoidanceCounts
import Green51GraphCountConcentration

/-! # Distinct graph flats and the lower tail of the full count -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical

noncomputable def pulled {n r : ℕ} (f : Hom n r) := fibre (graphQuot f) 0

theorem at_label {n r : ℕ} (f : Hom n r) (x : Cube n) (y : Cube r) :
    (split n r).symm (x,y)∈pulled f ↔ y=f x := by
  simp [pulled,fibre,graphQuot,sub_eq_zero]

theorem pulled_injective {n r : ℕ} : Function.Injective (@pulled n r) := by
  intro f g eqn
  apply LinearMap.ext
  intro x
  have h := (at_label f x (f x)).mpr rfl
  rw [eqn] at h
  exact (at_label g x _).mp h

theorem witness_tally {n r k : ℕ} (a : Fin k → Cube (n+r)) :
    (witnesses graph (splitTuple n r k a)).card≤ tally r (univ.image a) := by
  apply card_le_card_of_injOn pulled _ pulled_injective.injOn
  intro f hf
  have clean := (mem_filter.mp hf).2
  refine mem_filter.mpr ⟨mem_family.mpr ⟨graphQuot f,split_onto f,0,rfl⟩,Finset.disjoint_left.mpr ?_⟩
  intro z hz inside
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact (mem_compl.mp (Fintype.mem_piFinset.mp clean i)) ((graph_nodes f _).mpr
    (sub_eq_zero.mp ((mem_filter.mp inside).2)))

theorem lower_fraction (n k : ℕ) {r : ℕ} (hr : 0< r) (large : 1≤ graphMean n r k) :
    ((univ.filter (fun a : Fin k → Cube (n+r) => (tally r (univ.image a):ℝ)≤ graphMean n r k/2)).card:ℝ)/
      pop n r k ≤ 4*((r:ℝ)*(2:ℝ)^(r*r)/(graphMean n r k)^(1/(r:ℝ))) := by
  have count : (univ.filter (fun a : Fin k → Cube (n+r) => (tally r (univ.image a):ℝ)≤ graphMean n r k/2)).card≤
      (univ.filter (fun a : Trial n r k => ((witnesses graph a).card:ℝ)≤ graphMean n r k/2)).card := by
    apply card_le_card_of_injOn (splitTuple n r k) _ (splitTuple n r k).injective.injOn
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(Nat.cast_le.mpr (witness_tally a)).trans (mem_filter.mp ha).2⟩
  have ans := graph_lower_half n k hr large
  rw [sample_count] at ans
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by unfold pop;positivity)).trans ans

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.at_label
#print axioms Green51FlatMultiplicityLaw.pulled_injective
#print axioms Green51FlatMultiplicityLaw.witness_tally
#print axioms Green51FlatMultiplicityLaw.lower_fraction
