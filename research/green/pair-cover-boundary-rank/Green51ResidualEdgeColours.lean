import Green51StarBoundaryWords
import Green51LocalEdgeColourIncidences

/-! # An independent star in the residual binary edge labels -/

open scoped Pointwise

open Finset Module Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51BoundaryRank

variable {V : Type*} [DecidableEq V] {n : ℕ}

theorem column_colour_count (U : Submodule F (Word n)) (a : V → Word n) (H I : Finset V)
    (S : Submodule F (Word n)) (cols : ∀ i∈H,a i∈S)
    (rep : ∀ z∈S,∃ J⊆I,z+(∑ j∈J,a j)∈U) :
    (H.image (fun i => U.mkQ (a i))).card≤2^I.card := by
  classical
  let f (J : Finset V) := U.mkQ (∑ j∈J,a j)
  have sub : H.image (fun i => U.mkQ (a i)) ⊆ I.powerset.image f := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨J,ji,z⟩ := rep _ (cols i hi)
    have eq : U.mkQ (a i)+U.mkQ (∑ j∈J,a j)=0 := by
      rw [←map_add]
      exact (Submodule.Quotient.mk_eq_zero U).mpr z
    exact mem_image.mpr ⟨J,mem_powerset.mpr ji,by
      change U.mkQ (∑ j∈J,a j)=U.mkQ (a i)
      calc
        _ = 0+U.mkQ (∑ j∈J,a j) := (zero_add _).symm
        _ = (U.mkQ (a i)+U.mkQ (∑ j∈J,a j))+U.mkQ (∑ j∈J,a j) := by rw [eq]
        _ = _ := by rw [add_assoc,ZModModule.add_self,add_zero]⟩
  simpa only [card_powerset] using (card_le_card sub).trans card_image_le

theorem large_star_of_meeting (Q : V → V → Word n) (sym : ∀ i j,Q i j=Q j i)
    (T : Finset V) (U : Submodule F (Word n)) (meet : ∀ i∈T,∀ j∈T,i≠j → ∀ a∈T,∀ b∈T,a≠b → U.mkQ (Q i j)=U.mkQ (Q a b) →
      i=a ∨ i=b ∨ j=a ∨ j=b) (s : ℕ)
    (large : 4*2^s+1< T.card) :
    ∃ c∈T,∃ (I : Finset V) (S : Submodule F (Word n)),I⊆T.erase c ∧ s≤ I.card ∧
      Module.finrank F S=Module.finrank F U+I.card ∧
      ∀ z∈S,∃ J⊆I,z+(∑ j∈J,Q c j)∈U := by
  classical
  let q (i j : V) := U.mkQ (Q i j)
  have big : ∃ c∈T,2^s<((T.erase c).image (q c)).card := by
    by_contra! h
    have bound := colour_budget T q (fun i j => congrArg U.mkQ (sym i j)) (2^s) h
      meet
    omega
  obtain ⟨c,ct,many⟩ := big
  obtain ⟨I,S,it,_,cols,dim,rep⟩ := column_basis U (Q c) (T.erase c)
  have cap := column_colour_count U (Q c) (T.erase c) I S cols rep
  have enough : s≤ I.card := by
    by_contra! lt
    have exp := Nat.pow_le_pow_right (by decide : 0<2) lt.le
    change 2^s<((T.erase c).image (fun i => U.mkQ (Q c i))).card at many
    omega
  exact ⟨c,ct,I,S,it,enough,dim,rep⟩

end Green51BoundaryRank

#print axioms Green51BoundaryRank.column_colour_count
#print axioms Green51BoundaryRank.large_star_of_meeting
