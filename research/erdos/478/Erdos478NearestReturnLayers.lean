import Erdos478FactorialEndpointCounts

/-! Consecutive occurrences of equal residues on the full positive factorial interval. -/
namespace Erdos478.ReturnSpectrum
open Finset SplittingDensity
open scoped Classical
noncomputable section

def firstPositions {α : Type*} [DecidableEq α] (f : ℕ → α) (I : Finset ℕ) :=
  I.filter fun j => ∀ i∈I, i<j → f i≠f j

theorem first_card {α : Type*} [DecidableEq α] (f : ℕ → α) (I : Finset ℕ) :
    (firstPositions f I).card=(I.image f).card := by
  let J := firstPositions f I
  have inj : Set.InjOn f (J : Set ℕ) := by
    intro i hi j hj eq
    have h := mem_filter.mp hi
    have k := mem_filter.mp hj
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim (k.2 i h.1 lt eq)
    · exact same
    · exact False.elim (h.2 j k.1 gt eq.symm)
  have im : J.image f=I.image f := by
    ext y
    constructor
    · exact fun h => image_mono f (filter_subset _ _) h
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      let S := I.filter (fun i => f i=f j)
      have ne : S.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
      have hs := mem_filter.mp (min'_mem S ne)
      apply mem_image.mpr ⟨S.min' ne,mem_filter.mpr ⟨hs.1,?_⟩,hs.2⟩
      intro i hi lt eq
      exact (not_le_of_gt lt) (min'_le S i (mem_filter.mpr ⟨hi,eq.trans hs.2⟩))
  rw [←im,card_image_of_injOn inj]

def before (p K : ℕ) := (Ico 1 K).biUnion fun k => endpoints k p
def layer (p k : ℕ) := before p (k+1) \ before p k

theorem before_mono (p : ℕ) {k l : ℕ} (h : k≤l) : before p k⊆before p l := by
  intro j hj
  obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hj
  exact mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le h⟩,hit⟩

theorem total_layers (p K : ℕ) : ∑ k∈range K,(layer p k).card=(before p K).card := by
  induction K with
  | zero => simp [before]
  | succ K ih =>
    have sub := before_mono p (Nat.le_succ K)
    have le := card_le_card sub
    rw [sum_range_succ,ih,layer,card_sdiff_of_subset sub]
    exact Nat.add_sub_of_le le

theorem all_returns (p : ℕ) :
    before p p=Ico 1 p \ firstPositions (fun i => i.factorial%p) (Ico 1 p) := by
  ext j
  constructor
  · intro h
    obtain ⟨k,hk,hj⟩ := mem_biUnion.mp h
    obtain ⟨bounds,eq⟩ := mem_filter.mp hj
    obtain ⟨small,big⟩ := mem_Ico.mp bounds
    obtain ⟨pos,_⟩ := mem_Ico.mp hk
    apply mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,big⟩,?_⟩
    intro rep
    exact (mem_filter.mp rep).2 (j-k) (mem_Ico.mpr ⟨by omega,by omega⟩) (by omega) eq
  · intro h
    obtain ⟨hj,hn⟩ := mem_sdiff.mp h
    have fail : ¬∀ i∈Ico 1 p, i<j → i.factorial%p≠j.factorial%p :=
      fun hall => hn (mem_filter.mpr ⟨hj,hall⟩)
    push Not at fail
    obtain ⟨i,hi,lt,eq⟩ := fail
    obtain ⟨pos,_⟩ := mem_Ico.mp hi
    obtain ⟨_,big⟩ := mem_Ico.mp hj
    refine mem_biUnion.mpr ⟨j-i,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,big⟩,?_⟩⟩
    simpa only [show j-(j-i)=i by omega] using eq

theorem unit_deficit (p : ℕ) :
    ∑ k∈range p,(layer p k).card=p-1-((Ico 1 p).image (fun i => i.factorial%p)).card := by
  have sub : firstPositions (fun i => i.factorial%p) (Ico 1 p) ⊆ Ico 1 p := filter_subset _ _
  rw [total_layers,all_returns,card_sdiff_of_subset sub,first_card,Nat.card_Ico]

#print axioms firstPositions
#print axioms first_card
#print axioms before
#print axioms layer
#print axioms before_mono
#print axioms total_layers
#print axioms all_returns
#print axioms unit_deficit
end
end Erdos478.ReturnSpectrum
