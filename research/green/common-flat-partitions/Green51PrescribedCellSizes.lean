import Mathlib

/-! # Distributing the unused points among cells with prescribed sizes -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51ColouredSubbases

theorem quota_fibres {α : Type*} [DecidableEq α] {L : ℕ} (E : Finset α)
    (g : Fin L → ℕ) (total : ∑ i,g i = E.card) :
    ∃ F : Fin L → Finset α,univ.biUnion F=E ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧ ∀ i,(F i).card=g i := by
  classical
  have same : Fintype.card (Σ i : Fin L,Fin (g i))=Fintype.card E := by simpa using total
  let e := Fintype.equivOfCardEq same
  let emb (i : Fin L) : Fin (g i) ↪ α := ⟨fun j => (e ⟨i,j⟩).val,by
    intro a b eq'
    have h := e.injective (Subtype.ext eq')
    simpa using h⟩
  let F (i : Fin L) := univ.map (emb i)
  refine ⟨F,?_,?_,?_⟩
  · ext x
    constructor
    · intro mem
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp mem
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact (e ⟨i,j⟩).property
    · intro hx
      obtain ⟨⟨i,j⟩,h⟩ := e.surjective ⟨x,hx⟩
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨j,mem_univ _,congrArg Subtype.val h⟩⟩
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    obtain ⟨b,_,eq'⟩ := mem_map.mp hy
    exact ne (congrArg Sigma.fst (e.injective (Subtype.ext eq'.symm)))
  · intro i
    simp [F]

theorem complete_cells {α : Type*} [DecidableEq α] {L : ℕ} (A : Finset α)
    (C : Fin L → Finset α) (q : Fin L → ℕ) (inc : ∀ i,C i⊆A)
    (dis : Pairwise fun i j => Disjoint (C i) (C j))
    (fits : ∀ i,(C i).card≤q i) (total : ∑ i,q i=A.card) :
    ∃ K : Fin L → Finset α,univ.biUnion K=A ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      ∀ i,C i⊆K i ∧ (K i).card=q i := by
  classical
  let U := univ.biUnion C
  have cu (i : Fin L) : C i⊆U := fun x hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have ua : U⊆A := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact inc i h
  have ucard : U.card=∑ i,(C i).card := card_biUnion (fun i _ j _ h => dis h)
  have add : (∑ i,(q i-(C i).card))+(∑ i,(C i).card)=A.card := by
    rw [←sum_add_distrib,←total]
    exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (fits i))
  have diff : ∑ i,(q i-(C i).card)=(A\U).card := by rw [card_sdiff_of_subset ua,ucard];omega
  obtain ⟨F,full,separate,size⟩ := quota_fibres (A\U) _ diff
  have fu (i : Fin L) : F i⊆A\U := fun x hx => full ▸ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have cross (i j : Fin L) : Disjoint (C i) (F j) :=
    Finset.disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (fu j h')).2 (cu i h))
  refine ⟨fun i => C i∪F i,?_,?_,?_⟩
  · ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    constructor
    · rintro ⟨i,h|h⟩
      · exact inc i h
      · exact (mem_sdiff.mp (fu i h)).1
    · intro hx
      by_cases hu : x∈U
      · obtain ⟨i,_,h⟩ := mem_biUnion.mp hu
        exact ⟨i,Or.inl h⟩
      · have inF : x∈univ.biUnion F := full.symm ▸ mem_sdiff.mpr ⟨hx,hu⟩
        obtain ⟨i,_,h⟩ := mem_biUnion.mp inF
        exact ⟨i,Or.inr h⟩
  · intro i j h
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨dis h,cross i j⟩,
       Finset.disjoint_union_right.mpr ⟨(cross j i).symm,separate h⟩⟩
  · intro i
    exact ⟨subset_union_left,by rw [card_union_of_disjoint (cross i i),size];have h := fits i;omega⟩

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.quota_fibres
#print axioms Green51ColouredSubbases.complete_cells
