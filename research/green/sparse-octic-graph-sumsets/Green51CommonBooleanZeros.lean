import Green53PolynomialColours

/-! # A positive density of common zeros for bounded-degree Boolean equations through the origin -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped BigOperators Classical

namespace Green51TwistedGraphs

variable {U I : Type*} [AddCommGroup U] [DecidableEq I]
local notation "F" => ZMod 2

theorem product_degree (d : ℕ) (f : I → U → F) (s : Finset I)
    (hg : ∀ i ∈ s,Degree d (f i)) : Degree (d*s.card) (∏ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [card_empty,mul_zero,prod_empty];intro x;rfl
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,mul_add,mul_one,add_comm (d*s.card) d]
    exact degree_mul (hg i (mem_insert_self ..)) (ih (fun j hj => hg j (mem_insert_of_mem hj)))

theorem common_zeros [Fintype U] [Fintype I] (d : ℕ) (f : I → U → F)
    (degrees : ∀ i,Degree d (f i)) (anchor : ∀ i,f i 0=0) :
    Fintype.card U ≤ (univ.filter (fun x => ∀ i,f i x=0)).card*2^(d*Fintype.card I) := by
  classical
  let g : U → F := ∏ i : I,fun x => 1+f i x
  have degree : Degree (d*Fintype.card I) g := product_degree d _ univ
    (fun i _ => degree_complement (degrees i))
  have hit : g 0≠0 := by simp [g,Finset.prod_apply,anchor]
  have zz (x : U) : g x≠0 ↔ ∀ i,f i x=0 := by
    simp only [g,Finset.prod_apply,Finset.prod_ne_zero_iff,mem_univ,true_implies]
    apply forall_congr'
    intro i
    generalize f i x=v
    decide +revert
  simpa only [zz] using support_card g degree ⟨0,hit⟩

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.product_degree
#print axioms Green51TwistedGraphs.common_zeros
