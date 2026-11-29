import Green51SeventeenAffineExtensions
import Green51ElevenExtremalMass

/-! # Count marked extensions by insertion and deletion -/

open Finset Green50Downsets Green51TenDimensions
namespace Green51ElevenDeletions
local notation "V" => Cube 11

abbrev Level (n : ℕ) := {A : Finset V // A.card=n ∧ ¬∃ p, FlatAt A p}

private noncomputable def insertMarked (u : Σ A : Level 17, ↥(good A.val)) :
    Σ B : Level 18, ↥B.val := by
  classical
  have h := (good_iff u.1.property.1 _).mp u.2.property
  refine ⟨⟨insert u.2.val u.1.val,?_,h.2⟩,⟨u.2.val,mem_insert_self ..⟩⟩
  rw [card_insert_of_notMem h.1,u.1.property.1]

private noncomputable def eraseMarked (u : Σ B : Level 18, ↥B.val) :
    Σ A : Level 17, ↥(good A.val) := by
  classical
  have hx := u.2.property
  have eq := insert_erase hx
  have size : (u.1.val.erase u.2.val).card=17 := by rw [card_erase_of_mem hx,u.1.property.1]
  refine ⟨⟨u.1.val.erase u.2.val,size,?_⟩,⟨u.2.val,(good_iff size _).mpr ⟨notMem_erase _ _,?_⟩⟩⟩
  · rintro ⟨p,h⟩
    exact u.1.property.2 ⟨p,Green51FlatSections.flat_mono (erase_subset _ _) h⟩
  · rw [eq]; exact u.1.property.2

private theorem constant_sum (T : Type) [Fintype T] (v : ℕ) : (∑ _ : T,v)=v*Nat.card T := by
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _

theorem incidence_mass : 12 * Nat.card (Level 17) = 18 * Nat.card (Level 18) := by
  classical
  let e : (Σ A : Level 17, ↥(good A.val)) ≃ (Σ B : Level 18, ↥B.val) := {
    toFun := insertMarked
    invFun := eraseMarked
    left_inv := fun ⟨A,x⟩ => by
      have eq := erase_insert ((good_iff A.property.1 _).mp x.property).1
      apply Sigma.ext
      · exact Subtype.ext eq
      · apply (Subtype.heq_iff_coe_eq (fun z => by
          change z∈good ((insert x.val A.val).erase x.val) ↔ z∈good A.val
          rw [eq])).mpr
        rfl
    right_inv := fun ⟨B,x⟩ => by
      have eq := insert_erase x.property
      apply Sigma.ext
      · exact Subtype.ext eq
      · apply (Subtype.heq_iff_coe_eq (fun z => by
          change z∈insert x.val (B.val.erase x.val) ↔ z∈B.val
          rw [eq])).mpr
        rfl }
  have h := Nat.card_congr e
  rw [Nat.card_sigma,Nat.card_sigma] at h
  have card₁ (A : Level 17) : Nat.card ↥(good A.val)=12 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using twelve A.property.1 A.property.2
  have card₂ (B : Level 18) : Nat.card ↥B.val=18 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using B.property.1
  calc
    _ = ∑ _ : Level 17,12 := (constant_sum (Level 17) 12).symm
    _ = ∑ A : Level 17,Nat.card ↥(good A.val) := sum_congr rfl (fun A _ => (card₁ A).symm)
    _ = ∑ B : Level 18,Nat.card ↥B.val := h
    _ = ∑ _ : Level 18,18 := sum_congr rfl (fun B _ => card₂ B)
    _ = _ := constant_sum (Level 18) 18

theorem labelled_seventeen : Nat.card (Level 17)=1092416614568200064760364923585822720 := by
  have h := incidence_mass
  have v : Nat.card (Level 18)=728277743045466709840243282390548480 := Green51ElevenCone.labelled_total
  rw [v] at h
  omega

end Green51ElevenDeletions
#print axioms Green51ElevenDeletions.labelled_seventeen
