import Erdos722BinarySimplePartners

/-! # Counts of ordered independent simple characters, including the all-simple triples -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section

def triplePairs (d : ℕ) := (simplePairs d).filter fun p => Simple (p.1+p.2)

theorem mem_simple_pair {d : ℕ} (p : Datum d×Datum d) :
    p∈simplePairs d ↔ p.1∈pure (Option (Fin d)) ∧ p.2∈pure (Option (Fin d)) ∧ p.1≠p.2 := by
  simp only [simplePairs,mem_filter,masks_spec,pure,mem_univ,true_and]
  tauto

theorem pure_count (d : ℕ) : (pure (Option (Fin d))).card=3*(2^(d+1)-1) := by
  simpa [pure] using (simple_count (I:=Option (Fin d)))

theorem simple_pair_count (d : ℕ) :
    (simplePairs d).card=(3*(2^(d+1)-1))*(3*(2^(d+1)-1)-1) := by
  have eq : simplePairs d=(pure (Option (Fin d))).offDiag := by ext p;rw [mem_simple_pair,mem_offDiag]
  rw [eq,offDiag_card,pure_count,←Nat.mul_sub_one]

theorem triple_pair_count (d : ℕ) : (triplePairs d).card=3*(2^(d+1)-1)*2^(d+1) := by
  let F := pure (Option (Fin d))
  have mapt : (triplePairs d : Set (Datum d×Datum d)).MapsTo Prod.fst F := fun p hp =>
    ((mem_simple_pair p).mp (mem_filter.mp hp).1).1
  have size (m : Datum d) (hm : m∈F) :
      ((triplePairs d).filter fun p => p.1=m).card=2^(d+1) := by
    have eq : ((triplePairs d).filter fun p => p.1=m)=(partners m).image (Prod.mk m) := by
      ext ⟨n,k⟩
      simp only [mem_filter,triplePairs,mem_simple_pair,mem_image,partners,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_,hk,ne⟩,s⟩,rfl⟩
        exact ⟨k,⟨hk,ne.symm,s⟩,rfl,rfl⟩
      · rintro ⟨t,⟨ht,ne,s⟩,rfl,rfl⟩
        exact ⟨⟨⟨hm,ht,ne.symm⟩,s⟩,rfl⟩
    rw [eq,card_image_of_injective _ (Prod.mk_right_injective _),partner_count hm]
    simp
  rw [card_eq_sum_card_fiberwise mapt,sum_const_nat size,pure_count]

#print axioms simple_pair_count
#print axioms triple_pair_count
end
end Erdos722.PlaneSpectrum