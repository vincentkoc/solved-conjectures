import Erdos478BalancedCollisionFibers

/-! The balanced fiber sizes, and therefore the simultaneous maximal
collision-free coefficients, are determined by the division algorithm. -/
namespace Erdos478.BirthdayBounds
open Polynomial Multiset
open scoped Polynomial

theorem balanced_form (T : Multiset ℕ) (pos : 0<T.card) (spread : ∀ a∈T,∀ b∈T,a≤b+1) :
    T=replicate (T.card-T.sum%T.card) (T.sum/T.card)+replicate (T.sum%T.card) (T.sum/T.card+1) := by
  obtain ex := exists_mem_of_ne_zero (card_pos.mp pos)
  let a := Nat.find ex
  have ha : a∈T := Nat.find_spec ex
  let L := T.filter (Eq a)
  let H := T.filter fun x ↦ ¬a=x
  have part : L+H=T := filter_add_not _ _
  have low : L=replicate L.card a := eq_replicate_of_mem fun _ h ↦ (mem_filter.mp h).2.symm
  have high : H=replicate H.card (a+1) := by
    apply eq_replicate_of_mem
    intro x hx
    obtain ⟨h,ne⟩ := mem_filter.mp hx
    have lo : a≤x := Nat.find_min' ex h
    have hi := spread x h a ha
    omega
  have lc : 0<L.card := card_pos.mpr (by
    intro empty
    have keep : a∈L := mem_filter.mpr ⟨ha,rfl⟩
    simp only [empty,notMem_zero] at keep)
  have sizes : L.card+H.card=T.card := (card_add ..).symm.trans (congrArg card part)
  have eq : T=replicate L.card a+replicate H.card (a+1) := part.symm.trans (congrArg₂ (·+·) low high)
  have sum : T.sum=T.card*a+H.card := by
    calc T.sum=(replicate L.card a+replicate H.card (a+1)).sum := congrArg Multiset.sum eq
         _=T.card*a+H.card := by rw [Multiset.sum_add,sum_replicate,sum_replicate,←sizes];simp only [nsmul_eq_mul,Nat.cast_id];ring
  have lt : H.card<T.card := by omega
  have quot : T.sum/T.card=a := by rw [sum,Nat.mul_add_div pos,Nat.div_eq_of_lt lt,Nat.add_zero]
  have rem : T.sum%T.card=H.card := by rw [sum,Nat.mul_comm T.card a,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt lt]
  rw [quot,rem,show T.card-H.card=L.card by omega]
  exact eq

theorem maximal_enumerator (S : Multiset ℕ) (pos : 0<S.card) (h : ℕ) :
    (enumerator S).coeff h≤
    (factor (S.sum/S.card)^(S.card-S.sum%S.card)*factor (S.sum/S.card+1)^(S.sum%S.card)).coeff h := by
  obtain ⟨T,card,sum,spread,bound⟩ := balance_histogram S
  have eq := balanced_form T (card ▸ pos) spread
  rw [card,sum] at eq
  have hle := bound h
  simpa only [eq,enumerator,Multiset.map_add,Multiset.prod_add,map_replicate,prod_replicate] using hle

#print axioms balanced_form
#print axioms maximal_enumerator
end Erdos478.BirthdayBounds
