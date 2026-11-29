import Green33MooreLeeGeometry

/-! Opposite reflected translates bound each noncentral dilated count by
half the number of labels, up to one. -/
namespace Green33FiniteMoore
open Finset Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TopOrders Green33EvenOrderDefect Green33DilatedProfile Green33CrossDilation
open Green33TailEnergy Green33OddResidual
open scoped Classical
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem reflected_dilated_cap (D : Finset G) (prof : exact D) (st : reflectedPart D 0=D)
    (two : Function.Injective (twice:G→G)) (z:G) (nz : z≠0) :
    2*dilated D z ≤ D.card+2 := by
  let S (x:G) := D.filter (fun b=>x-twice b∈D)
  have negD (y:G) : -y∈D ↔ y∈D := by simpa only [st,zero_sub] using reflect_mem_iff D 0 y
  have sym : (S (-z)).card=(S z).card := by
    apply card_equiv (Equiv.neg G)
    intro a
    have eq : z-twice (-a) = -(-z-twice a) := by dsimp only [twice];abel
    simp only [S,Equiv.neg_apply,mem_filter,eq,negD]
  have ic : (S z ∩ S (-z)).card ≤ diffReps D (twice z) := by
    apply card_le_card_of_injOn (fun b=> (z-twice b, -z-twice b))
    · intro b hb
      obtain ⟨p,n⟩ := mem_inter.mp hb
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨(mem_filter.mp p).2,(mem_filter.mp n).2⟩,by change (z-twice b)-(-z-twice b)=twice z;dsimp only [twice];abel⟩
    · intro a ha b hb eq
      have e := congrArg Prod.fst eq
      exact two (sub_right_inj.mp e)
  have nonzero : twice z≠0 := fun e=>nz (two (e.trans (show twice (0:G)=0 by simp [twice]).symm))
  rw [shifted_diff D 0 st,zero_add] at ic
  have off := prof (twice z);rw [if_neg nonzero] at off
  have uc : (S z ∪ S (-z)).card≤D.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have eq := card_union_add_card_inter (S z) (S (-z))
  have f : dilated D z=(S z).card := (double_count D z).symm.trans (slope_inputs D twice z)
  omega

#print axioms reflected_dilated_cap
end Green33FiniteMoore
