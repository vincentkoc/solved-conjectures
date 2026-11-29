import Mathlib

/-! Convolving a mixed additive cover once more controls every self-sum
multiplicity of a set that is itself a basis. -/
namespace Green33MixedKernel
open Finset
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def mix (B C : Finset G) (z : G) : ℕ := ∑ c∈C, if z-c∈B then 1 else 0

theorem mix_mass (B C : Finset G) : (∑ z, mix B C z)=B.card*C.card := by
  have shift (c : G) : (∑ z:G, if z-c∈B then 1 else 0)=B.card := by
    have h := Equiv.sum_comp (Equiv.addRight (-c)) (fun z=>if z∈B then (1:ℕ) else 0)
    change (∑ z, if z+ -c∈B then (1:ℕ) else 0)=_ at h
    simp only [←sub_eq_add_neg] at h
    exact h.trans (by simp)
  simp only [mix]
  rw [sum_comm]
  simp [shift,mul_comm]

theorem mix_pos (B C : Finset G) (full : B+C=univ) (z : G) : 1 ≤ mix B C z := by
  have hit : z∈B+C := by rw [full]; exact mem_univ _
  obtain ⟨b,hb,c,hc,eq⟩ := mem_add.mp hit
  have rev : z-c=b := by rw [←eq,add_sub_cancel_right]
  have one := single_le_sum (s:=C) (f:=fun x=>if z-x∈B then 1 else 0)
    (fun x _=>Nat.zero_le _) hc
  simpa only [rev,if_pos hb,mix] using one

theorem mixed_surplus (B C : Finset G) (full : B+C=univ) :
    (∑ z, (mix B C z-1)) + Fintype.card G = B.card*C.card := by
  rw [←mix_mass]
  calc
    _ = ∑ z:G,((mix B C z-1)+1) := by simp [sum_add_distrib]
    _ = _ := sum_congr rfl (fun z _=>Nat.sub_add_cancel (mix_pos B C full z))

omit [Fintype G] in
theorem interchange (B C : Finset G) (x : G) :
    (∑ c∈C, mix B B (x-c)) = ∑ b∈B, mix B C (x-b) := by
  simp only [mix]
  rw [sum_comm]
  simp only [sub_right_comm x]

theorem mixed_row_cap (B C : Finset G) (basis : B+B=univ) (cover : B+C=univ) (s : G) :
    mix B B s + C.card + Fintype.card G ≤ B.card + B.card*C.card + 1 := by
  have hit : (0:G)∈B+C := by rw [cover]; exact mem_univ _
  obtain ⟨_,_,c,hc,_⟩ := mem_add.mp hit
  let x := s+c
  let e (y : G) := mix B C y-1
  let reflect : G ≃ G := ⟨fun b=>x-b,fun b=>x-b,sub_sub_cancel x,sub_sub_cancel x⟩
  have sum_e : (∑ b,e (x-b))=∑ y,e y := Equiv.sum_comp reflect e
  have all := mixed_surplus B C cover
  change (∑ y,e y)+_= _ at all
  have extra : (∑ b∈B,e (x-b)) ≤ ∑ y,e y := by
    rw [←sum_e]; exact sum_le_sum_of_subset (subset_univ _)
  have point (b : G) : mix B C (x-b)=e (x-b)+1 := (Nat.sub_add_cancel (mix_pos B C cover _)).symm
  have upper : (∑ c∈C,mix B B (x-c)) ≤ (∑ y,e y)+B.card := by
    rw [interchange]
    simpa [point,sum_add_distrib] using
      Nat.add_le_add_right extra B.card
  have small := sum_le_sum (s:=C.erase c) (fun z _=>mix_pos B B basis (x-z))
  have split := sum_erase_add C (fun z=>mix B B (x-z)) hc
  have xc : x-c=s := add_sub_cancel_right s c
  rw [xc] at split
  simp [card_erase_of_mem hc] at small
  have positive := card_pos.mpr (show C.Nonempty from ⟨c,hc⟩)
  omega

#print axioms mix_mass
#print axioms mix_pos
#print axioms mixed_surplus
#print axioms interchange
#print axioms mixed_row_cap
end Green33MixedKernel
