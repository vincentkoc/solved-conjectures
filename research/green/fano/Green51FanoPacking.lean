import Green51CriticalFano

/-! # Independent sets in the presence of a Fano plane -/

namespace Green51CriticalColours
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
theorem fano_density {D A : Finset G} (fano : HasFano D) (avoid : ∀ d∈D, d∉A+A) :
    8*A.card ≤ Fintype.card G := by
  classical
  obtain ⟨U,dim,hit⟩ := fano
  let : Fintype U := Fintype.ofFinite _
  let pack (t : A × U) : G := (t.1:G)+(t.2:G)
  have inj : Function.Injective pack := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eq
    change (a:G)+(u:G)=(b:G)+(v:G) at eq
    have pair : (a:G)+(b:G)=(u:G)+(v:G) := by
      calc
        _ = ((a:G)+(u:G)) + ((b:G)+(u:G)) := by rw [add_add_add_comm,ZModModule.add_self,add_zero]
        _ = _ := by rw [eq,add_add_add_comm,ZModModule.add_self,zero_add,add_comm]
    have hzero : (u:G)+(v:G)=0 := by
      by_contra nz
      exact avoid _ (hit _ (U.add_mem u.property v.property) nz) (pair ▸ add_mem_add a.property b.property)
    have eu : u=v := by
      apply Subtype.ext
      exact add_right_cancel (hzero.trans (ZModModule.add_self (v:G)).symm)
    have ea : a=b := by
      subst v
      exact Subtype.ext (add_right_cancel eq)
    exact Prod.ext ea eu
  have count := Fintype.card_le_of_injective pack inj
  have cu : Fintype.card U=8 := by
    rw [Module.card_eq_pow_finrank (K:=F),dim,ZMod.card]
    decide
  simpa [Fintype.card_prod,cu,mul_comm] using count
end Green51CriticalColours

#print axioms Green51CriticalColours.fano_density
