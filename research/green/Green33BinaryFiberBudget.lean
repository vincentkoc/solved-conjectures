import Green33TorsionDeficitCount

/-! A quotient of order two measures the imbalance between the two
parts of any full ordinary basis. -/
namespace Green33TorsionDeficit
open Finset
open scoped Pointwise Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem binary_value (v:ZMod 2):v=0 ∨ v=1:=by fin_cases v <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem odd_fiber_budget (φ:G→+ZMod 2) (onto:Function.Surjective φ) (A:Finset G) (full:A+A=univ) :
    Fintype.card G≤2*(A.filter (fun a=>φ a=0)).card*(A.filter (fun a=>φ a=1)).card := by
  let B (v:ZMod 2):=univ.filter (fun x:G=>φ x=v)
  let C (v:ZMod 2):=A.filter (fun x:G=>φ x=v)
  obtain ⟨w,hw⟩:=onto 1
  have same:(B 0).card=(B 1).card:=by
    apply card_bij' (fun x _=>x+w) (fun x _=>x-w)
    · intro x hx;exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,(mem_filter.mp hx).2,hw,zero_add]⟩
    · intro x hx;exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub,(mem_filter.mp hx).2,hw,sub_self]⟩
    · intros;abel
    · intros;abel
  have part:(B 0).card+(B 1).card=Fintype.card G:=by
    rw [←card_union_of_disjoint]
    · have eq:B 0∪B 1=univ:=by
        apply eq_univ_of_forall;intro a
        rcases binary_value (φ a) with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [eq,card_univ]
    rw [disjoint_left];intro x h z
    exact zero_ne_one (((mem_filter.mp h).2).symm.trans (mem_filter.mp z).2)
  have sub:B 1⊆C 0+C 1:=by
    intro x hx
    obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp (show x∈A+A from full ▸ mem_univ _)
    have value:φ a+φ b=1:=by rw [←map_add,eq];exact (mem_filter.mp hx).2
    rcases binary_value (φ a) with even|odd
    · rw [even,zero_add] at value
      exact mem_add.mpr ⟨a,mem_filter.mpr ⟨ha,even⟩,b,mem_filter.mpr ⟨hb,value⟩,eq⟩
    have e:φ b=0:=by
      rcases binary_value (φ b) with h|h
      · exact h
      rw [odd,h] at value;exact False.elim ((by decide : ¬((1:ZMod 2)+1=1)) value)
    exact mem_add.mpr ⟨b,mem_filter.mpr ⟨hb,e⟩,a,mem_filter.mpr ⟨ha,odd⟩,(add_comm ..).trans eq⟩
  have bound:=(card_le_card sub).trans (card_add_le ..)
  change Fintype.card G≤2*(C 0).card*(C 1).card
  rw [Nat.mul_assoc];omega

#print axioms odd_fiber_budget
end Green33TorsionDeficit
