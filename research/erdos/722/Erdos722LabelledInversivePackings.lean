import Erdos722CommonStarPackings

/-! A labelled packing of classical and Suzuki–Tits circle systems with a
prescribed common star. The block union counts the shared star only once. -/
namespace Erdos722.InversivePacking
open Finset OvoidSections
open scoped Classical
noncomputable section

theorem family_union {I V : Type*} [Fintype I] [DecidableEq V] (D : I → Finset (Finset V)) (i₀ : I)
    (z : V) (a b : ℕ) (sz : ((D i₀).filter (fun B ↦ z∈B)).card=a)
    (offsz : ∀ i,((D i).filter (fun B ↦ z∉B)).card=b)
    (shared : ∀ i j,i≠j → ∀ B,B∈D i ∧ B∈D j ↔ B∈D i ∧ z∈B) :
    (univ.biUnion D).card=a+Fintype.card I*b := by
  classical
  let S := (D i₀).filter (fun B ↦ z∈B)
  let F (i : I) := (D i).filter (fun B ↦ z∉B)
  have all : univ.biUnion D = S∪univ.biUnion F := by
    ext B
    constructor
    · intro mem
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp mem
      by_cases atz : z∈B
      · apply mem_union_left
        by_cases same : i=i₀
        · exact mem_filter.mpr ⟨same ▸ hi,atz⟩
        · exact mem_filter.mpr ⟨((shared i i₀ same B).mpr ⟨hi,atz⟩).2,atz⟩
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hi,atz⟩⟩)
    · intro mem
      rcases mem_union.mp mem with h|h
      · exact mem_biUnion.mpr ⟨i₀,mem_univ _,(mem_filter.mp h).1⟩
      · obtain ⟨i,hi,hit⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hit).1⟩
  have sep : Disjoint S (univ.biUnion F) := disjoint_left.mpr (by
    intro B hS hF
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hF
    exact (mem_filter.mp hi).2 (mem_filter.mp hS).2)
  have pair : (↑(univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro B hi hj
    exact (mem_filter.mp hi).2 (((shared i j ne B).mp ⟨(mem_filter.mp hi).1,(mem_filter.mp hj).1⟩).2)
  rw [all,card_union_of_disjoint sep,card_biUnion pair,show S.card=a from sz]
  simp only [show ∀ i,(F i).card=b from offsz,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

theorem inversive_packings (m : ℕ) (hm : 0 < m) :
    let q := 2^(2*m+1)
    let n := 3*q*(q-1)/2
    ∀ z : Fin (q^2+1),∃ D : Fin n ↪ Finset (Finset (Fin (q^2+1))),
      (∀ i,(D i).IsBlockDesign 3 (q+1) ∧ (D i).card=q*(q^2+1)) ∧
      (∀ i j,i≠j → (D i∩D j).card=q*(q+1) ∧ (∀ B,B∈D i ∧ B∈D j ↔ B∈D i ∧ z∈B)) ∧
      (univ.biUnion (fun i ↦ D i)).card=q*(q+1)+n*(q^2*(q-1)) := by
  classical
  let K := GaloisField 2 (2*m+1)
  let : Fintype K := Fintype.ofFinite K
  let q := 2^(2*m+1)
  let n := 3*q*(q-1)/2
  have ord : Fintype.card K=q := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card 2 _ (by omega)
  have size : Fintype.card (Label K)=q^2+1 := by simp [Label,ord,pow_two]
  let f := Fintype.equivFinOfCardEq size
  have num : Fintype.card (Parameter K)=n := by
    have h := parameter_card (K:=K)
    rw [ord] at h
    dsimp [n]
    omega
  let I := (Fintype.equivFinOfCardEq num).symm
  let i₀ : Fin n := I.symm (Sum.inr (1,0))
  let θ := iterateFrobenius K 2 (m+1)
  dsimp only
  intro z
  let e := f.trans (Equiv.swap (f none) z)
  have ez : e none=z := by simp [e]
  let D (i : Fin n) := onLabels (chartNorm θ (I i)) e
  have st (i : Fin n) : (D i).IsBlockDesign 3 (q+1) := by
    have h := PointedProduct.relabel_design e (each_design θ (tits_field_power m ord) (I i))
    rw [ord] at h
    change ((design _).map e.finsetCongr.toEmbedding).IsBlockDesign 3 _
    rw [map_eq_image]
    exact h
  have shared (i j : Fin n) (ne : i≠j) (B : Finset (Fin (q^2+1))) :
      B∈D i ∧ B∈D j ↔ B∈D i ∧ z∈B := by
    obtain ⟨b,rfl⟩ := e.finsetCongr.surjective B
    have pt : z∈e.finsetCongr b ↔ none∈b := by rw [←ez];simp [Equiv.finsetCongr_apply]
    rw [pt]
    simpa only [D,onLabels,mem_map_equiv,Equiv.symm_apply_apply] using common_iff m hm ord (I.injective.ne ne) b
  have qp : 2≤q := Nat.one_lt_pow (by omega) (by decide)
  have counts (i : Fin n) := OffPencil.quadratic_design_counts qp (Fintype.card_fin _) _ (st i) z
  have inject : Function.Injective D := by
    intro i j eq
    by_contra ne
    have positive : 0<q^2*(q-1) := Nat.mul_pos (pow_pos (by omega) _) (by omega)
    obtain ⟨B,hB⟩ := card_pos.mp ((counts i).2.2.symm ▸ positive)
    obtain ⟨inside,miss⟩ := mem_filter.mp hB
    exact miss (((shared i j ne B).mp ⟨inside,eq ▸ inside⟩).2)
  refine ⟨⟨D,inject⟩,fun i ↦ ⟨st i,(counts i).1⟩,?_,?_⟩
  · intro i j ne
    have same : D i∩D j=(D i).filter (fun B ↦ z∈B) := by
      ext B
      simpa only [mem_inter,mem_filter] using shared i j ne B
    exact ⟨same ▸ (counts i).2.1,shared i j ne⟩
  · change (univ.biUnion D).card=q*(q+1)+n*(q^2*(q-1))
    simpa only [Fintype.card_fin] using family_union D i₀ z _ _ (counts i₀).2.1 (fun i ↦ (counts i).2.2) shared

#print axioms family_union
#print axioms inversive_packings
end
end Erdos722.InversivePacking
