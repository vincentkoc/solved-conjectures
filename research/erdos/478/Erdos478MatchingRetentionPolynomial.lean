import Erdos478RestrictionBinomialMoments

/-! The bivariate enumerator simultaneously records the number of
retained indices and the number of fully retained matching edges. -/
namespace Erdos478.IndexRestrictions
open Finset
variable {α β R : Type*} [DecidableEq α] [CommRing R]
variable (V : Finset α) (E : Finset β) (ends : β → Finset α)
variable (inside : ∀ e∈E,ends e⊆V) (two : ∀ e∈E,(ends e).card=2)
variable (matching : (E : Set β).PairwiseDisjoint ends)

include matching two in
theorem marked_vertices {A : Finset β} (sub : A⊆E) : (A.biUnion ends).card=2*A.card := by
  have dis : (A : Set β).PairwiseDisjoint ends := fun _ he _ hf ne ↦ matching (sub he) (sub hf) ne
  rw [card_biUnion dis]
  rw [sum_congr rfl (fun e he ↦ two e (sub he)),sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

include inside two matching in
theorem retention_polynomial (u v z : R) :
    ∑ J∈V.powerset,subsetWeight V J u v*z^(surviving E ends J).card=
      (u+v)^(V.card-2*E.card)*(v^2+2*u*v+z*u^2)^E.card := by
  let b := u+v
  have enough : 2*E.card≤V.card := by
    rw [←marked_vertices E ends two matching (A:=E) Subset.rfl]
    apply card_le_card
    intro j hj
    obtain ⟨e,he,hj⟩ := mem_biUnion.mp hj
    exact inside e he hj
  calc
    _ = ∑ A∈E.powerset,(z-1)^A.card*(u^(A.biUnion ends).card*b^(V.card-(A.biUnion ends).card)) := by
      simpa only [sub_add_cancel,b] using restriction_transform V E ends inside u v (z-1)
    _ = b^(V.card-2*E.card)* ∑ A∈E.powerset,((z-1)*u^2)^A.card*(b^2)^(E.card-A.card) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro A hA
      have sub := mem_powerset.mp hA
      have le := card_le_card sub
      rw [marked_vertices E ends two matching sub,
        show V.card-2*A.card=(V.card-2*E.card)+2*(E.card-A.card) by omega,pow_add,
        mul_pow,pow_mul,pow_mul]
      ring
    _ = _ := by
      rw [sum_pow_mul_eq_add_pow]
      congr 2
      dsimp [b]
      ring

include inside two matching in
theorem retention_pgf (u z : R) :
    ∑ J∈V.powerset,subsetWeight V J u (1-u)*z^(surviving E ends J).card=(1-u^2+u^2*z)^E.card := by
  rw [retention_polynomial V E ends inside two matching,show u+(1-u)=1 by ring,one_pow,one_mul]
  congr 1
  ring

#print axioms marked_vertices
#print axioms retention_polynomial
#print axioms retention_pgf
end Erdos478.IndexRestrictions
