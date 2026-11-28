import Erdos722LatinShiftCounting

/-! # Counting independent Latin fillings under local restrictions -/
namespace Erdos722.PathTransport
open Finset LatinFillings
open scoped Classical
noncomputable section

/-- Multiply a common local bound over the chosen sites. No hypothesis is
made on the remaining sites or on dependencies defining the event E. -/
theorem product_site_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (k : ℕ) (P : I → Quasigroup → Prop) (E : (I → Quasigroup) → Prop)
    (localBound : ∀ i∈A, k*Nat.card {q // P i q}≤55296)
    (restrict : ∀ f, E f → ∀ i∈A, P i (f i)) :
    k^A.card*Nat.card {f // E f} ≤ 55296^(Fintype.card I) := by
  let Good (i : I) (q : Quasigroup) := i∈A → P i q
  let code (f : {f // E f}) (i : I) : {q // Good i q} := ⟨f.val i,restrict f.val f.prop i⟩
  have inj : Function.Injective code := by
    intro x y eq
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun eq i))
  have le := Nat.card_le_card_of_injective code inj
  let c (i : I) := Nat.card {q // Good i q}
  have count : Nat.card {f // E f} ≤ ∏ i, c i := by
    change Nat.card {f // E f} ≤ Nat.card (∀ i, {q // Good i q}) at le
    rwa [Nat.card_pi] at le
  let w (i : I) : ℕ := if i∈A then k else 1
  have each (i : I) : w i*c i ≤ 55296 := by
    by_cases h : i∈A
    · simpa only [w,if_pos h,c,Good,h,true_implies] using localBound i h
    · have card := Nat.card_le_card_of_injective (fun x : {q // Good i q} => x.val) Subtype.val_injective
      simpa only [w,if_neg h,one_mul,c,latin_cube_count] using card
  have weights : ∏ i, w i=k^A.card := by
    change (∏ i, if i∈A then k else 1)=_
    rw [← prod_filter]
    simp
  calc
    _ ≤ (∏ i, w i)*(∏ i, c i) := by rw [weights];exact Nat.mul_le_mul_left _ count
    _ = ∏ i, w i*c i := (prod_mul_distrib ..).symm
    _ ≤ ∏ _i : I, 55296 := prod_le_prod' (fun i _ => each i)
    _ = _ := by simp

theorem product_fixed_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (t : I → Assignment) (E : (I → Quasigroup) → Prop)
    (nonzero : ∀ i∈A, t i≠0)
    (restrict : ∀ f, E f → ∀ i∈A, fixedBy (t i) (f i)) :
    3^A.card*Nat.card {f // E f} ≤ 55296^(Fintype.card I) :=
  product_site_bound A 3 (fun i => fixedBy (t i)) E (fun i hi => fixed_cube_bound _ (nonzero i hi)) restrict

#print axioms product_site_bound
#print axioms product_fixed_bound
end
end Erdos722.PathTransport
