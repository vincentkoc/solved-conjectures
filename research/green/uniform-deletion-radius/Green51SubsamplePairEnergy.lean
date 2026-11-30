import Green51RootedMissingSums
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Bounding the overlap of a subsample by the fifth representation moment -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

def weight {n : ℕ} (A : Finset (Cube n)) (d : Cube n) := (representatives A d).card

def interaction {n : ℕ} (A U : Finset (Cube n)) := ∑ p∈U.offDiag,weight A (p.1+p.2)

def fifth {n : ℕ} (A : Finset (Cube n)) := ∑ z∈(univ:Finset (Cube n)).erase 0,(weight A z)^5

theorem ordered_sum {α : Type*} [DecidableEq α] (U : Finset α) (f : α→α→ℕ) :
    ∑ p∈U.offDiag,f p.1 p.2=∑ x∈U,∑ y∈U.erase x,f x y := by
  classical
  have eq : U.offDiag=(U×ˢU).filter (fun p => p.1≠p.2) := by
    ext p;simp only [mem_offDiag,mem_product,mem_filter];tauto
  rw [eq,sum_filter,sum_product]
  apply sum_congr rfl
  intro x hx
  have e : U.erase x=U.filter (fun y => x≠y) := by ext y;simp [ne_comm,and_comm]
  rw [e,sum_filter]

theorem fiber_bound {n : ℕ} {A U : Finset (Cube n)} (sub : U⊆A) (z : Cube n) :
    (U.offDiag.filter (fun p => p.1+p.2=z)).card ≤ weight A z := by
  classical
  let Q := U.offDiag.filter (fun p => p.1+p.2=z)
  have maps (p : Cube n×Cube n) (hp : p∈Q) : p.1∈representatives A z := by
    obtain ⟨pair,eq⟩ := mem_filter.mp hp
    obtain ⟨a,b,_⟩ := mem_offDiag.mp pair
    exact mem_filter.mpr ⟨sub a,by simpa only [←eq,add_right_comm p.1 p.2,ZModModule.add_self,zero_add] using sub b⟩
  have inj : Set.InjOn Prod.fst (↑Q:Set (Cube n×Cube n)) := by
    intro p hp q hq h
    apply Prod.ext h
    have eq := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    rw [h] at eq
    exact add_left_cancel eq
  exact card_le_card_of_injOn _ maps inj

theorem weighted_fourth {n : ℕ} {A U : Finset (Cube n)} (sub : U⊆A) :
    ∑ p∈U.offDiag,(weight A (p.1+p.2))^4 ≤ fifth A := by
  classical
  let Z := (univ:Finset (Cube n)).erase 0
  let f (p : Cube n×Cube n) := p.1+p.2
  have maps (p) (hp : p∈U.offDiag) : f p∈Z := by
    apply mem_erase.mpr ⟨?_,mem_univ _⟩
    intro zero
    apply (mem_offDiag.mp hp).2.2
    calc p.1 = (p.1+p.2)+p.2 := by rw [add_assoc,ZModModule.add_self,add_zero]
         _ = _ := by rw [show p.1+p.2=0 from zero,zero_add]
  have grp := sum_fiberwise_of_maps_to (s:=U.offDiag) (t:=Z) (g:=f) maps (fun p => (weight A (f p))^4)
  apply le_of_eq_of_le grp.symm
  apply sum_le_sum
  intro z hz
  have c : ∀ p∈U.offDiag.filter (fun p => f p=z),(weight A (f p))^4=(weight A z)^4 :=
    fun p hp => by rw [(mem_filter.mp hp).2]
  rw [sum_congr rfl c,sum_const,nsmul_eq_mul]
  have h := Nat.mul_le_mul_right ((weight A z)^4) (fiber_bound sub z)
  change (U.offDiag.filter (fun p => f p=z)).card*(weight A z)^4≤(weight A z)^5
  simpa only [pow_succ (weight A z) 4,Nat.mul_comm] using h

theorem interaction_bound {n : ℕ} {A U : Finset (Cube n)} (sub : U⊆A) :
    (interaction A U)^4 ≤ U.card^6*fifth A := by
  let P := U.offDiag
  let w (p : Cube n×Cube n) := weight A (p.1+p.2)
  have a := sum_mul_sq_le_sq_mul_sq (R:=ℕ) P (fun _ => 1) w
  have b := sum_mul_sq_le_sq_mul_sq (R:=ℕ) P (fun _ => 1) (fun p => (w p)^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a b
  have m : P.card≤U.card^2 := by simp only [P,offDiag_card,sq];omega
  have b' : (∑ p∈P,(w p)^2)^2 ≤ U.card^2*fifth A := calc
    _ ≤ P.card*(∑ p∈P,(w p)^4) := by simpa only [←pow_mul,Nat.reduceMul,Nat.cast_id] using b
    _ ≤ _ := Nat.mul_le_mul m (weighted_fourth sub)
  have a' := (Nat.pow_le_pow_left (a.trans (Nat.mul_le_mul_right _ m)) 2)
  rw [mul_pow,←pow_mul,←pow_mul] at a'
  change (∑ p∈P,w p)^4 ≤ _
  calc _ ≤ U.card^4*(∑ p∈P,(w p)^2)^2 := a'
       _ ≤ U.card^4*(U.card^2*fifth A) := Nat.mul_le_mul_left _ b'
       _ = _ := by ring

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.weight
#print axioms Green51HereditaryEditRadius.interaction
#print axioms Green51HereditaryEditRadius.fifth
#print axioms Green51HereditaryEditRadius.ordered_sum
#print axioms Green51HereditaryEditRadius.fiber_bound
#print axioms Green51HereditaryEditRadius.weighted_fourth
#print axioms Green51HereditaryEditRadius.interaction_bound
