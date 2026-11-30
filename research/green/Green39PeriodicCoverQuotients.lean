import Green39FullCoverPeriods
import Green39ExpansionQuotients

/-! # Full covers and period groups under inverse image from a quotient -/

open Finset Green39ExpansionQuotients Green39FullCoverPeriods
open scoped Classical Pointwise

namespace Green39PeriodicCoverQuotients

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem lift_cover (H : AddSubgroup G) (A : Finset G) (W : Finset (G ⧸ H)) :
    A+lift H W=univ ↔ A.image (QuotientAddGroup.mk' H)+W=univ := by
  let φ := QuotientAddGroup.mk' H
  constructor
  · intro cov
    apply eq_univ_of_forall
    intro g
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H g
    obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (show x∈A+lift H W by rw [cov];exact mem_univ _)
    refine mem_add.mpr ⟨φ a,mem_image_of_mem _ ha,φ b,(mem_lift ..).mp hb,?_⟩
    exact (map_add φ a b).symm.trans (congrArg φ e)
  · intro cov
    apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (show φ x∈A.image φ+W by rw [cov];exact mem_univ _)
    obtain ⟨a₀,hA,rep⟩ := mem_image.mp ha
    rw [←rep] at eq
    refine mem_add.mpr ⟨a₀,hA,x-a₀,(mem_lift ..).mpr ?_,by abel⟩
    change φ (x-a₀)∈W
    rwa [map_sub,←eq,add_sub_cancel_left]

theorem periods_lift (H : AddSubgroup G) (W : Finset (G ⧸ H)) :
    H≤periods (lift H W) := by
  intro a ha
  apply (mem_periods ..).mpr
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a',ha',y,hy,rfl⟩ := mem_add.mp hx
    obtain rfl := mem_singleton.mp ha'
    apply (mem_lift ..).mpr
    rw [map_add,show QuotientAddGroup.mk' H a'=0 from (QuotientAddGroup.eq_zero_iff a').mpr ha,zero_add]
    exact (mem_lift ..).mp hy
  · simp

theorem lift_image (B : Finset G) (H : AddSubgroup G) (per : H≤periods B) :
    lift H (B.image (QuotientAddGroup.mk' H))=B := by
  ext x
  rw [mem_lift]
  constructor
  · intro hx
    obtain ⟨b,hb,eq⟩ := mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := (QuotientAddGroup.mk'_eq_mk' H).mp eq
    rw [←(mem_periods B a).mp (per ha)]
    exact mem_add.mpr ⟨a,mem_singleton_self _,b,hb,add_comm a b⟩
  · exact mem_image_of_mem _

#print axioms lift_cover
#print axioms periods_lift
#print axioms lift_image

end Green39PeriodicCoverQuotients
