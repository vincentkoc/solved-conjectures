import Erdos478SharpSignCeilings
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.BigOperators.Pi

/-! Every coset in a cyclic quotient of the sign cube has a representative
with at most one negative coordinate. -/
namespace Erdos478.ParityResolved
open Equiv Finset QuotientGroup
open scoped Classical
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] (W : Subgroup (I → ℤˣ))

omit [Fintype I] [DecidableEq I] in
theorem sign_quotient_square (x : (I → ℤˣ) ⧸ W) : x^2=1 := by
  obtain ⟨t,rfl⟩ := QuotientGroup.mk_surjective x
  have sq : t^2=1 := funext fun i ↦ by
    change (t i)^2=1
    rcases Int.units_eq_one_or (t i) with h|h <;> rw [h] <;> decide
  exact (map_pow (QuotientGroup.mk' W) t 2).symm.trans (sq ▸ map_one _)

omit [DecidableEq I] in
theorem cyclic_sign_card [c : IsCyclic ((I → ℤˣ) ⧸ W)] : Nat.card ((I → ℤˣ) ⧸ W)∣2 := by
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp c
  rw [←hg]
  exact orderOf_dvd_of_pow_eq_one (sign_quotient_square W g)

theorem odd_single_le_one (i : I) (s : ℤˣ) : oddCoordinates (Pi.mulSingle i s)≤1 := by
  change (univ.filter (fun j ↦ (Pi.mulSingle i s : I → ℤˣ) j≠1)).card≤1
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have same (j : I) (h : (Pi.mulSingle i s : I → ℤˣ) j≠1) : j=i := by
    by_contra ne
    exact h (Pi.mulSingle_eq_of_ne ne _)
  exact (same a (mem_filter.mp ha).2).trans (same b (mem_filter.mp hb).2).symm

theorem minOdd_cyclic [IsCyclic ((I → ℤˣ) ⧸ W)] (z : I → ℤˣ) : minOdd W z≤1 := by
  let f := QuotientGroup.mk' W
  by_cases h : f z=1
  · have member : (1 : I → ℤˣ)*z⁻¹∈W := by
      apply (QuotientGroup.eq_one_iff _).mp
      change f (1*z⁻¹)=1
      simp [h]
    exact ((minOdd_spec W z).2 ⟨1,member⟩).trans (by simp [oddCoordinates])
  · have non : Nontrivial ((I → ℤˣ) ⧸ W) := ⟨f z,1,h⟩
    have sz : Nat.card ((I → ℤˣ) ⧸ W)=2 := by
      have hi := Nat.le_of_dvd (by decide : 0<2) (cyclic_sign_card W)
      have lo := Finite.one_lt_card (α:=((I → ℤˣ) ⧸ W))
      omega
    obtain ⟨u,_,unique⟩ := (Nat.card_eq_two_iff' 1).mp sz
    have exists_i : ∃ i,f (Pi.mulSingle i (z i))≠1 := by
      by_contra! all
      apply h
      calc
        _ = f (∏ i,Pi.mulSingle i (z i)) := congrArg f (univ_prod_mulSingle z).symm
        _ = _ := by rw [map_prod]; simp [all]
    obtain ⟨i,hi⟩ := exists_i
    have eq := (unique _ hi).trans (unique _ h).symm
    have member : Pi.mulSingle i (z i)*z⁻¹∈W :=
      by simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem (N:=W) (x:=Pi.mulSingle i (z i)) (y:=z)).mp eq
    exact ((minOdd_spec W z).2 ⟨_,member⟩).trans (odd_single_le_one i _)

#print axioms sign_quotient_square
#print axioms cyclic_sign_card
#print axioms odd_single_le_one
#print axioms minOdd_cyclic
end
end Erdos478.ParityResolved
