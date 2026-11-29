import Mathlib.Tactic

/-! # Parity obstruction for equal absolute binary character sums -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset

theorem four_dvd_square_root {s : ℤ} (h : 8∣s^2) : 4∣s := by
  have eq := Int.emod_eq_zero_of_dvd h
  rw [pow_two,Int.mul_emod] at eq
  have rem := Int.emod_nonneg s (by decide : (8:ℤ)≠0)
  have lt := Int.emod_lt_of_pos s (by decide : (0:ℤ)<8)
  have cases : s%8=0 ∨ s%8=4 := by interval_cases (s%8) <;> norm_num at *
  omega

theorem no_odd_multiplier {s q z t : ℤ} (pos : 0<q) (four : 4∣q) (sq : s^2=2*q)
    (odd : Odd t) (eq : s*t=q*z) : False := by
  obtain ⟨a,ha⟩ := four
  have eight : 8∣s^2 := ⟨a,by rw [sq,ha]; ring⟩
  have sf := four_dvd_square_root eight
  have sn : s≠0 := fun bad => by rw [bad] at sq; norm_num at sq; omega
  have cancel : s*z=2*t := by
    apply mul_left_cancel₀ sn
    linear_combination z*sq-2*eq
  have two : (4:ℤ)∣2*t := cancel ▸ dvd_mul_of_dvd_left sf z
  obtain ⟨b,hb⟩ := odd
  omega

theorem signed_count {I : Type*} (S : Finset I) (f : I→ℤ) (s : ℤ)
    (h : ∀ i∈S, f i=s ∨ f i= -s) :
    ∃ t : ℤ, t%2=(S.card:ℤ)%2 ∧ ∑ i∈S, f i=s*t := by
  classical
  let P := S.filter (fun i => f i=s)
  let N := S.filter (fun i => f i≠s)
  have dis : Disjoint P N := by
    refine disjoint_left.mpr (fun i hp hn => (mem_filter.mp hn).2 (mem_filter.mp hp).2)
  have all : P∪N=S := by ext i; simp [P,N]; tauto
  have cs := card_union_of_disjoint dis
  rw [all] at cs
  have left : ∑ i∈P, f i=(P.card:ℤ)*s := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl (fun _ hi => (mem_filter.mp hi).2)
  have right : ∑ i∈N, f i=(N.card:ℤ)*(-s) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl (fun i hi => (h i (mem_filter.mp hi).1).resolve_left (mem_filter.mp hi).2)
  refine ⟨(P.card:ℤ)-N.card,by omega,?_⟩
  rw [←all,sum_union dis,left,right]; ring

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.four_dvd_square_root
#print axioms Green51ReciprocalLabels.no_odd_multiplier
#print axioms Green51ReciprocalLabels.signed_count
