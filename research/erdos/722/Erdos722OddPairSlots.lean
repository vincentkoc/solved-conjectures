import Erdos722CyclicMatchingCounts

/-! Count extensions of a prescribed point labelling that match two blocks by a right translation. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def freeHeads {A B : Finset G} (U : Finset G) (e : ↥A ≃ ↥B) : Finset A :=
  univ.filter fun x => x.val∉U ∧ (e x).val∉U

theorem pinned_matching_bound {U A B : Finset G} (e : ↥A ≃ ↥B) (a : G)
    (V : Finset (Perm G)) (agree : ∀ g∈V,∀ h∈V,∀ x∈U,g x=h x)
    (hit : ∀ g∈V,∀ x : ↥A,g (e x).val=g x.val*a) :
    V.card≤(Fintype.card G)^(freeHeads U e).card*(Fintype.card G-(U∪A∪B).card).factorial := by
  classical
  let key (g : Perm G) : ↥(freeHeads U e) → G := fun x => g x.val.val
  have cover : ∀ g∈V,key g∈(univ : Finset (↥(freeHeads U e) → G)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise cover]
  apply (sum_le_sum ?_).trans_eq
    (show (∑ _v : ↥(freeHeads U e) → G,(Fintype.card G-(U∪A∪B).card).factorial)=_ by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe]
      rfl)
  intro v _
  apply CyclicPacking.completion_bound
  intro g hg h hh
  obtain ⟨gm,gk⟩ := mem_filter.mp hg
  obtain ⟨hm,hk⟩ := mem_filter.mp hh
  have sameHead (x : ↥A) : g x.val=h x.val := by
    by_cases hx : x.val∈U
    · exact agree _ gm _ hm _ hx
    by_cases hy : (e x).val∈U
    · have eq := agree _ gm _ hm _ hy
      rw [hit _ gm x,hit _ hm x] at eq
      exact mul_right_cancel eq
    · have free : x∈freeHeads U e := mem_filter.mpr ⟨mem_univ _,hx,hy⟩
      exact congrFun (gk.trans hk.symm) (⟨x,free⟩ : ↥(freeHeads U e))
  intro x hx
  rcases mem_union.mp hx with hu | hb
  · rcases mem_union.mp hu with hu | ha
    · exact agree _ gm _ hm _ hu
    · exact sameHead ⟨x,ha⟩
  · let y : ↥B := ⟨x,hb⟩
    have eq := congrArg (·*a) (sameHead (e.symm y))
    rw [←hit _ gm,←hit _ hm] at eq
    simpa only [apply_symm_apply,y] using eq

theorem determined_shift_bound {U A B : Finset G} (e : ↥A ≃ ↥B)
    (pin : ∃ x : ↥A,x.val∈U ∧ (e x).val∈U) (V : Finset (Perm G))
    (agree : ∀ g∈V,∀ h∈V,∀ x∈U,g x=h x)
    (hit : ∀ g∈V,∃ a : G,∀ x : ↥A,g (e x).val=g x.val*a) :
    V.card≤(Fintype.card G)^(freeHeads U e).card*(Fintype.card G-(U∪A∪B).card).factorial := by
  classical
  obtain null|⟨h,hh⟩ := V.eq_empty_or_nonempty
  · simp [null]
  obtain ⟨x,hx,hy⟩ := pin
  obtain ⟨a,ha⟩ := hit h hh
  apply pinned_matching_bound e a V agree
  intro g hg
  obtain ⟨b,hb⟩ := hit g hg
  have cancel : h x.val*b=h x.val*a := by
    rw [←agree g hg h hh _ hx,←hb x,agree g hg h hh _ hy,ha x,agree g hg h hh _ hx]
  exact mul_left_cancel cancel ▸ hb

theorem arbitrary_shift_bound {U A B : Finset G} (e : ↥A ≃ ↥B) (V : Finset (Perm G))
    (agree : ∀ g∈V,∀ h∈V,∀ x∈U,g x=h x)
    (hit : ∀ g∈V,∃ a : G,∀ x : ↥A,g (e x).val=g x.val*a) :
    V.card≤Fintype.card G*((Fintype.card G)^(freeHeads U e).card*
      (Fintype.card G-(U∪A∪B).card).factorial) := by
  classical
  let family (a : G) := V.filter fun g => ∀ x : ↥A,g (e x).val=g x.val*a
  have cover : V⊆univ.biUnion family := by
    intro g hg
    obtain ⟨a,ha⟩ := hit g hg
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hg,ha⟩⟩
  have each (a : G) := pinned_matching_bound e a (family a)
    (fun g hg h hh => agree g (mem_filter.mp hg).1 h (mem_filter.mp hh).1)
    (fun _ hg => (mem_filter.mp hg).2)
  exact ((card_le_card cover).trans card_biUnion_le).trans
    ((sum_le_sum (fun a _ => each a)).trans_eq (by simp))

def doublePins {A B : Finset G} (U : Finset G) (e : ↥A ≃ ↥B) : Finset A :=
  univ.filter fun x => x.val∈U ∧ (e x).val∈U

omit [Group G] [Fintype G] in
theorem free_and_pinned_card {U A B : Finset G} (e : ↥A ≃ ↥B) :
    (freeHeads U e).card + (A∩U).card + (B∩U).card = A.card+(doublePins U e).card := by
  classical
  let L : Finset A := univ.filter fun x => x.val∈U
  let R : Finset A := univ.filter fun x => (e x).val∈U
  have left (H : Finset G) : ((univ : Finset H).filter fun x => x.val∈U).card=(H∩U).card := by
    let inc : H ↪ G := Function.Embedding.subtype _
    have map : ((univ : Finset H).filter fun x => x.val∈U).map inc=H∩U := by
      ext x
      constructor
      · intro hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
        exact mem_inter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
      · intro hx
        obtain ⟨h,u⟩ := mem_inter.mp hx
        exact mem_map.mpr ⟨⟨x,h⟩,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩
    simpa only [card_map] using congrArg Finset.card map
  have cl : L.card=(A∩U).card := left A
  have cr : R.card=(B∩U).card := by
    have map : R.map e.toEmbedding=univ.filter (fun y : ↥B => y.val∈U) := by
      ext y
      simp [R,mem_map_equiv]
    exact (by simpa only [card_map] using congrArg Finset.card map : R.card=_).trans (left B)
  have free : freeHeads U e=(L∪R)ᶜ := by ext x;simp [freeHeads,L,R]
  have both : doublePins U e=L∩R := by ext x;simp [doublePins,L,R]
  have union := card_union_add_card_inter L R
  have total := card_compl_add_card (L∪R)
  rw [free,both,←cl,←cr]
  simp only [Fintype.card_coe] at total
  omega

#print axioms freeHeads
#print axioms arbitrary_shift_bound
#print axioms doublePins
#print axioms free_and_pinned_card
#print axioms pinned_matching_bound
#print axioms determined_shift_bound
end
end Erdos722.OddRegularPoisson
