import Erdos478EndpointCertificate

/-! Counting occupied cells and decoding an oriented pair of distinct collisions. -/
namespace Erdos478.EndpointSpacing
open Finset PrimeSpacing
open scoped Classical
noncomputable section

abbrev CloseWitness (p h r : ℕ) := (c : closeConfigs h r) ×
  signatureStarts p (c.val.1.val+1) (c.val.2.1.val+1) c.val.2.2.val

def lastCollision {p h r : ℕ} (w : CloseWitness p h r) : ℕ×ℕ :=
  (w.2.val+w.1.val.2.2.val,w.1.val.2.1.val+1)

theorem witness_count (p h r : ℕ) : Fintype.card (CloseWitness p h r)=closeMass p h r := by
  simp only [CloseWitness,Fintype.card_sigma,Fintype.card_coe,closeMass]
  exact Finset.sum_attach (closeConfigs h r) (fun c => (signatureStarts p (c.1.val+1) (c.2.1.val+1) c.2.2.val).card)

theorem pair_witness {p h r : ℕ} {x y : ℕ×ℕ}
    (cx : Collision p x.1 x.2) (cy : Collision p y.1 y.2) (ne : x≠y)
    (le : x.1≤y.1) (xk : x.2≤h) (endpt : y.1+y.2≤x.1+h)
    (near : y.1≤x.1+r) (left : x.1+x.2≤y.1+y.2+r) (right : y.1+y.2≤x.1+x.2+r) :
    ∃ w : CloseWitness p h r,lastCollision w=y := by
  have xpositive := cx.2.1
  have ypositive := cy.2.1
  let c : Config h r := (⟨x.2-1,by omega⟩,⟨y.2-1,by omega⟩,⟨y.1-x.1,by omega⟩)
  have one : c.1.val+1=x.2 := Nat.sub_add_cancel xpositive
  have two : c.2.1.val+1=y.2 := Nat.sub_add_cancel ypositive
  have off : x.1+c.2.2.val=y.1 := by dsimp [c];omega
  have hc : c∈closeConfigs h r := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    dsimp only
    rw [one,two]
    omega
  have pos : x.1<p := by have := cx.2.2.1;omega
  have start : x.1∈signatureStarts p (c.1.val+1) (c.2.1.val+1) c.2.2.val := by
    apply mem_filter.mpr
    rw [one,two,off]
    exact ⟨mem_range.mpr pos,cx,cy,by simpa using ne⟩
  refine ⟨⟨⟨c,hc⟩,⟨x.1,start⟩⟩,?_⟩
  exact Prod.ext off two

theorem cell_cover {α β γ : Type*} [DecidableEq α] [DecidableEq β] [Fintype γ]
    (F : Finset α) (box : α→β) (decode : γ→α)
    (hit : ∀ x∈F, ∀ y∈F, x≠y → box x=box y →
        (∃ w, decode w=x) ∨ ∃ w, decode w=y) :
    F.card≤(F.image box).card+Fintype.card γ := by
  let V := univ.image decode
  let R := F\V
  have inj : Set.InjOn box (R : Set α) := by
    intro x hx y hy eq
    have a := mem_sdiff.mp hx
    have b := mem_sdiff.mp hy
    by_contra ne
    rcases hit x a.1 y b.1 ne eq with ⟨w,e⟩|⟨w,e⟩
    · exact a.2 (mem_image.mpr ⟨w,mem_univ _,e⟩)
    · exact b.2 (mem_image.mpr ⟨w,mem_univ _,e⟩)
  have sub : F⊆R∪V := by
    intro x hx
    by_cases hv : x∈V
    · exact mem_union_right _ hv
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hv⟩)
  have size : R.card≤(F.image box).card := by
    rw [←card_image_of_injOn inj]
    exact card_le_card (image_mono box sdiff_subset)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add size
    (card_image_le.trans_eq (Finset.card_univ (α:=γ)))))

#print axioms pair_witness
#print axioms cell_cover
end
end Erdos478.EndpointSpacing
