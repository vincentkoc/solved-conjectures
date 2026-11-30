import Green39ListExpansionMinimum

/-! # Period subgroups detected by an addition with no cardinality increase -/

open Finset
open scoped Classical Pointwise

namespace Green39FullCoverPeriods

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def periods (B : Finset G) : AddSubgroup G where
  carrier := {x | ({x}:Finset G)+B=B}
  zero_mem' := zero_add B
  add_mem' := by
    intro x y hx hy
    change ({x}:Finset G)+B=B at hx
    change ({y}:Finset G)+B=B at hy
    change ({x+y}:Finset G)+B=B
    rw [←singleton_add_singleton,add_assoc,hy,hx]
  neg_mem' := by
    intro x hx
    change ({x}:Finset G)+B=B at hx
    change ({-x}:Finset G)+B=B
    calc
      ({-x}:Finset G)+B = {-x}+({x}+B) := by rw [hx]
      _ = B := by rw [←add_assoc,singleton_add_singleton,neg_add_cancel];exact zero_add B

theorem mem_periods (B : Finset G) (x : G) :
    x∈periods B ↔ ({x}:Finset G)+B=B := Iff.rfl

theorem no_growth (B S : Finset G) (ne : S.Nonempty) (eq : (B+S).card=B.card) [Fintype G] :
    S.card ≤ Nat.card (periods B) := by
  classical
  obtain ⟨s,hs⟩ := ne
  have same (x : G) (hx : x∈S) : ({x}:Finset G)+B=B+S := by
    apply eq_of_subset_of_card_le
    · rw [add_comm]
      exact add_subset_add_left (singleton_subset_iff.mpr hx)
    · simp [eq]
  have yes (x : G) (hx : x∈S) : x-s∈periods B := by
    apply (mem_periods ..).mpr
    calc
      ({x-s}:Finset G)+B = {-s}+({x}+B) := by rw [←add_assoc,singleton_add_singleton];congr 2;abel
      _ = {-s}+({s}+B) := by rw [same x hx,same s hs]
      _ = B := by rw [←add_assoc,singleton_add_singleton,neg_add_cancel];exact zero_add B
  let H := periods B
  have inj : Function.Injective (fun x : {x // x∈S} => (⟨x.val-s,yes _ x.property⟩ : H)) := by
    intro x y h
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))
  simpa [Nat.card_eq_fintype_card,H] using Fintype.card_le_of_injective _ inj

theorem add_periods [Fintype G] (B : Finset G) : B+(periods B : Set G).toFinset=B := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨b,hb,p,hp,rfl⟩ := mem_add.mp hx
    have eq := (mem_periods B p).mp (by simpa using hp)
    rw [←eq]
    exact mem_add.mpr ⟨p,mem_singleton_self _,b,hb,add_comm p b⟩
  · intro x hx
    exact mem_add.mpr ⟨x,hx,0,by simp,add_zero x⟩

theorem repeat_periods [Fintype G] (B : Finset G) (r : ℕ) :
    B+r • (periods B : Set G).toFinset=B := by
  induction r with
  | zero => simp
  | succ r ih => rw [succ_nsmul,←add_assoc,ih,add_periods]

#print axioms no_growth
#print axioms add_periods
#print axioms repeat_periods

end Green39FullCoverPeriods
