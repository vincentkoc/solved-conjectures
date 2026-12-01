import CunninghamJonesOddFieldLattice

/-! Odd Jones degrees for the source specialization, including all parameter
parities, and a nontrivial intersection at coprime polynomial degrees. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module
open scoped Classical
noncomputable section

theorem source_constant_even (t : ℕ) : Even (jonesConstant t) :=
  ⟨(2^t+1)/3,by unfold jonesConstant;omega⟩

theorem source_odd_layer (t : ℕ) {j : ℕ} (oj : Odd j) :
    localSplitting (localJones t j)=oddLayer (orderOf (2:ZMod j)) := by
  rw [←(finite_jones_maps t j).1]
  exact odd_field_is_layer (source_constant_even t) oj

theorem source_odd_inclusion (s t : ℕ) {j k : ℕ} (oj : Odd j) (ok : Odd k) :
    localSplitting (localJones s j)≤localSplitting (localJones t k) ↔
      orderOf (2:ZMod j)∣orderOf (2:ZMod k) := by
  rw [source_odd_layer s oj,source_odd_layer t ok,layer_inclusion (odd_order_pos oj) (odd_order_pos ok)]

theorem source_odd_product {ι : Type*} (S : Finset ι) (t j : ι → ℕ)
    (od : ∀ i∈S, Odd (j i)) :
    let P := S.prod (fun i => localJones (t i) (j i))
    let d := S.lcm (fun i => orderOf (2:ZMod (j i)))
    localSplitting P=oddLayer d ∧ finrank ℚ_[2] P.SplittingField=d := by
  have h := odd_products S (fun i => jonesConstant (t i)) j (fun i _ => source_constant_even (t i)) od
  have eq : S.prod (fun i => finiteLocal (jonesConstant (t i)) (j i))=
      S.prod (fun i => localJones (t i) (j i)) :=
    Finset.prod_congr rfl (fun i _ => (finite_jones_maps _ _).1)
  dsimp only at h ⊢
  rw [←eq]
  exact h

theorem cubic_quintic_overlap (s t : ℕ) :
    localSplitting (localJones s 3)⊓localSplitting (localJones t 5)=localSplitting (localJones s 3) ∧
    finrank ℚ_[2] ↥(localSplitting (localJones s 3)⊓localSplitting (localJones t 5))=2 := by
  have o3 : orderOf (2:ZMod 3)=2 := by
    simpa only [show 2^2-1=3 by decide] using (order_two_mersenne (h:=2) (by decide))
  have o5 : orderOf (2:ZMod 5)=4 := by
    let a := orderOf (2:ZMod 5)
    have pos : 0<a := odd_order_pos (by decide : Odd 5)
    have bound : a≤4 := Nat.le_of_dvd (by decide) ((order_mod_conductor 5 4).mpr (by decide))
    have modEq := (order_mod_conductor 5 a).mp (dvd_refl _)
    change a=4
    interval_cases a <;> first | rfl | norm_num [Nat.ModEq] at modEq
  rw [source_odd_layer s (by decide : Odd 3),source_odd_layer t (by decide : Odd 5),o3,o5,
    odd_layer_intersection (by decide) (by decide),show Nat.gcd 2 4=2 by decide,odd_layer_degree (by decide : 0<2)]
  exact ⟨rfl,rfl⟩

#print axioms source_odd_product
#print axioms source_odd_inclusion
#print axioms cubic_quintic_overlap
end
end CunninghamChain.JonesFactorCounting.TameFields
