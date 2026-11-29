import Erdos722SlopeProfileMultiplicity

/-! # Summing any selected profile strata in a finite parameter box -/
namespace Erdos722.SlopeCensus
open Module Finset
noncomputable section

abbrev Box (d : ℕ) := Fin (d+1) × Fin (d+1) × Fin (d+1) × Fin (d+1) × Fin (d+1)

def coordinatesOf {d : ℕ} (q : Box d) : Key :=
  let (k,a,b,c,h) := q
  (k.val,a.val,b.val,c.val,h.val)

theorem coordinatesOf_injective {d : ℕ} : Function.Injective (coordinatesOf (d:=d)) := by
  rintro ⟨k,a,b,c,h⟩ ⟨l,e,f,g,i⟩ eq
  simpa only [coordinatesOf,Prod.mk.injEq,Fin.val_inj] using eq

def boundedKey {d : ℕ} (z : Coordinates d) : Box d := by
  let q := key z
  have bounds := key_bounds z (show key z=(q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2) from rfl)
  exact (⟨q.1,Nat.lt_succ_of_le bounds.1⟩,⟨q.2.1,Nat.lt_succ_of_le bounds.2.1⟩,
    ⟨q.2.2.1,Nat.lt_succ_of_le bounds.2.2.1⟩,⟨q.2.2.2.1,Nat.lt_succ_of_le bounds.2.2.2.1⟩,
    ⟨q.2.2.2.2,Nat.lt_succ_of_le bounds.2.2.2.2⟩)

theorem key_of_box {d : ℕ} (z : Coordinates d) : coordinatesOf (boundedKey z)=key z := rfl

def selectedCount (d : ℕ) (select : Key → Bool) :=
  ∑ q : Box d,if select (coordinatesOf q) then multiplicity d (coordinatesOf q) else 0

theorem selected_card (d : ℕ) (select : Key → Bool) :
    Nat.card {z : Coordinates d // select (key z)=true}=selectedCount d select := by
  classical
  let pack := fun z : {z : Coordinates d // select (key z)=true} => boundedKey z.1
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv pack),Nat.card_sigma,selectedCount]
  apply sum_congr rfl
  intro q _
  by_cases good : select (coordinatesOf q)=true
  · rw [if_pos good]
    let e : {x // pack x=q} ≃ {z : Coordinates d // key z=coordinatesOf q} := {
      toFun := fun x => ⟨x.1.1,congrArg coordinatesOf x.2⟩
      invFun := fun z => ⟨⟨z.1,z.2.symm ▸ good⟩,coordinatesOf_injective z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (key_card _)
  · rw [if_neg good]
    let : IsEmpty {x // pack x=q} := ⟨fun x => good (show select (coordinatesOf q)=true from
      (show key x.1.1=coordinatesOf q from congrArg coordinatesOf x.2) ▸ x.1.2)⟩
    exact Nat.card_of_isEmpty

#print axioms coordinatesOf_injective
#print axioms selected_card
end
end Erdos722.SlopeCensus
