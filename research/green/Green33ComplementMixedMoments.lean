import Green33BipartiteMixedEnergy
import Green33ComplementExceptionalRows
import Green33ReflectionRigidity

/-! An energy estimate for the exceptional differences among two translates. -/

namespace Green33ComplementEnergy

open Finset Green33Projection Green33TailEnergy Green33BipartiteEnergy Green33Multiplicity
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def doubled (B : Finset G) := B.image fun x => x+x

theorem mixed_energy_cs (T C : Finset G) :
    (T.addEnergy C)^2 ≤ T.addEnergy T * C.addEnergy C := by
  have eq (A B : Finset G) : A.addEnergy B = ∑ t,diffReps A t * diffReps B t :=
    (addEnergy_eq_sum_sq A B).trans (mixed_energy A B).symm
  rw [eq T C,eq T T,eq C C]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq (R := ℕ) univ (diffReps T) (diffReps C)

theorem self_energy_le_cube (A : Finset G) : A.addEnergy A ≤ A.card^3 := by
  have single (s : G) : reps A s ≤ A.card := by
    rw [← Green33ReflectionRigidity.card_reflectedPart]
    exact card_filter_le ..
  have mass : ∑ s,reps A s = A.card^2 := by
    simpa [reps,sq] using sum_card_fiberwise_eq_card_filter (A ×ˢ A) univ
      (fun p : G × G => p.1+p.2)
  have en : A.addEnergy A = ∑ s,(reps A s)^2 := addEnergy_eq_sum_sq A A
  rw [en]
  calc
    _ ≤ ∑ s,A.card*reps A s := sum_le_sum fun s _ => by
      simpa only [sq] using Nat.mul_le_mul_right (reps A s) (single s)
    _ = _ := by rw [← mul_sum,mass]; ring

theorem exceptional_energy (B C : Finset G) (s : G) :
    (exceptional B C s).card^4 ≤ C.card^5 * (doubled B).addEnergy (doubled B) := by
  let D := doubled B
  let Y := C.image (s+·)
  let Q := (D ×ˢ C).filter fun p => p.1+p.2∈Y
  let f (p : G × G) := (s+p.1-p.2,p.2)
  have inj : Function.Injective f := by
    intro p q he
    have hv := congrArg Prod.snd he
    have hd := congrArg Prod.fst he
    change p.2=q.2 at hv
    change s+p.1-p.2=s+q.1-q.2 at hd
    rw [hv] at hd
    exact Prod.ext (add_left_cancel (sub_left_inj.mp hd)) hv
  have sub : Set.MapsTo f (exceptional B C s : Set (G×G)) (Q : Set (G×G)) := by
    intro p hp
    obtain ⟨hC,a,ha,eq⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hC
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨a,ha,eq⟩,hv⟩,?_⟩
    change s+p.1-p.2+p.2∈Y
    rw [sub_add_cancel]
    exact mem_image_of_mem _ hu
  have count := card_le_card_of_injOn f sub inj.injOn
  have bound : Q.card^2 ≤ Y.card * D.addEnergy C := card_sq_le_card_mul_addEnergy D C Y
  have cy : Y.card=C.card := card_image_of_injective _ (add_right_injective s)
  rw [cy] at bound
  have pairs := (Nat.pow_le_pow_left count 2).trans bound
  calc
    _ = ((exceptional B C s).card^2)^2 := by ring
    _ ≤ (C.card*D.addEnergy C)^2 := Nat.pow_le_pow_left pairs 2
    _ = C.card^2*(D.addEnergy C)^2 := mul_pow _ _ _
    _ ≤ C.card^2*(D.addEnergy D*C.addEnergy C) := by
      exact Nat.mul_le_mul_left _ (mixed_energy_cs D C)
    _ ≤ C.card^2*(D.addEnergy D*C.card^3) := by gcongr; exact self_energy_le_cube C
    _ = _ := by dsimp [D]; ring

#print axioms mixed_energy_cs
#print axioms self_energy_le_cube
#print axioms exceptional_energy

end Green33ComplementEnergy
