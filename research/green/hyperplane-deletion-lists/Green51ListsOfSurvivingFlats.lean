import Green51SimultaneousFlatDeletion
import Green51DeletionQuantifiers

/-! # Lower and upper bounds for the number of preselected affine flats -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffineMultiplicity Green51DeletionPolicy Module
open scoped Classical Pointwise
namespace Green51DeletionMenus

def listed (n k b L t : ℕ) : Prop :=
  ∀ A : Finset (Cube n), A.card=k →
    ∃ menu : Finset (AffineSubspace (ZMod 2) (Cube n)), menu.card ≤ L ∧
      (∀ S∈menu,(S:Set (Cube n)).Nonempty ∧ n ≤ finrank (ZMod 2) S.direction+b) ∧
      ∀ B ⊆ A,(A\B).card ≤ t → ∃ S∈menu,∀ z∈S,z∈B+B

theorem list_cost {n k b L t : ℕ} (hk : k ≤ 2^n) (hb : b<n) (law : listed n k b L t) :
    t < L*(capacity n k b/2) := by
  obtain ⟨A,size,allbad⟩ := defeat_shortlist hk hb
  obtain ⟨menu,length,good,protect⟩ := law A size
  obtain ⟨B,inc,price,fail⟩ := allbad menu good
  by_contra! low
  obtain ⟨S,hs,yes⟩ := protect B inc (price.trans ((Nat.mul_le_mul_right _ length).trans low))
  obtain ⟨z,hz,gone⟩ := fail S hs
  exact gone (yes z hz)

theorem singleton_iff {n k b t : ℕ} (hk : k ≤ 2^n) (hb : b<n) :
    listed n k b 1 t ↔ preselected n k b t := by
  constructor
  · intro law
    apply (preselected_iff hk hb).mpr
    have bound := list_cost hk hb law
    simp only [one_mul] at bound
    omega
  · intro law A size
    obtain ⟨S,hs,dim,good⟩ := law A size
    refine ⟨{S},by simp,?_,fun B inc price => ⟨S,by simp,good B inc price⟩⟩
    simpa using And.intro hs dim

theorem adaptive_list {n k b t : ℕ} (law : reselected n k b t) :
    listed n k b (k.choose (k-t)) t := by
  classical
  intro A size
  let family := A.powersetCard (k-t)
  have hit (C) (hc : C∈family) : ∃ S : AffineSubspace (ZMod 2) (Cube n),
      (S:Set (Cube n)).Nonempty ∧ n ≤ finrank (ZMod 2) S.direction+b ∧ ∀ z∈S,z∈C+C := by
    obtain ⟨inc,sz⟩ := mem_powersetCard.mp hc
    exact law A size C inc (by rw [card_sdiff_of_subset inc,sz,size];omega)
  let pick C := if hc : C∈family then (hit C hc).choose else ⊤
  have spec (C) (hc : C∈family) :
      ((pick C:Set (Cube n))).Nonempty ∧ n ≤ finrank (ZMod 2) (pick C).direction+b ∧
      ∀ z∈pick C,z∈C+C := by
    have eq : pick C=(hit C hc).choose := dif_pos hc
    rw [eq]
    exact (hit C hc).choose_spec
  refine ⟨family.image pick,?_,?_,?_⟩
  · exact card_image_le.trans (by simp [family,size])
  · intro S hs
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hs
    exact ⟨(spec C hc).1,(spec C hc).2.1⟩
  · intro B inc cost
    rw [card_sdiff_of_subset inc,size] at cost
    obtain ⟨C,sub,sz⟩ := exists_subset_card_eq (s:=B) (show k-t ≤ B.card by omega)
    have hc : C∈family := mem_powersetCard.mpr ⟨sub.trans inc,sz⟩
    refine ⟨pick C,mem_image.mpr ⟨C,hc,rfl⟩,fun z hz => ?_⟩
    obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp ((spec C hc).2.2 z hz)
    exact mem_add.mpr ⟨x,sub hx,y,sub hy,eq⟩

end Green51DeletionMenus

#print axioms Green51DeletionMenus.listed
#print axioms Green51DeletionMenus.list_cost
#print axioms Green51DeletionMenus.singleton_iff
#print axioms Green51DeletionMenus.adaptive_list
