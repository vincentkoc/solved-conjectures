import Green53CriticalOverlapMass

/-! # Binary derivatives of graph masks after adding one quadratic pair -/

open scoped Pointwise

open Finset
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {X : Type*} [Fintype X] [AddCommGroup X] [Module F X]

noncomputable def derivative_count (q : X→F) (u : X) (a : F) :=
  (univ.filter fun x => q (x+u)+q x=a).card

def complementary (q t : X→F) : Prop :=
  ∀ u : X,u≠0 → ∀ a : F,derivative_count q u a+derivative_count t u a=Fintype.card X

def extend_pair (q : X→F) (x : X×(F×F)) : F := q x.1+x.2.1*x.2.2

theorem pair_flip_count : ∀ (u : F×F) (a b c : F),u≠0 →
    (univ.filter fun v : F×F =>
      (b+(v.1+u.1)*(v.2+u.2))+(c+v.1*v.2)=a).card=2 := by decide

theorem extension_derivative (q : X→F) (u : X) (v : F×F) (a : F) :
    derivative_count (extend_pair q) (u,v) a =
      if v=0 then 4*derivative_count q u a else 2*Fintype.card X := by
  classical
  let A (x : X) := univ.filter fun z : F×F =>
    (q (x+u)+(z.1+v.1)*(z.2+v.2))+(q x+z.1*z.2)=a
  have eqn : derivative_count (extend_pair q) (u,v) a=∑ x,(A x).card := by
    unfold derivative_count
    have eq : (univ.filter fun z : X×(F×F) => extend_pair q (z+(u,v))+extend_pair q z=a)=
        univ.biUnion (fun x => ({x}:Finset X)×ˢ A x) := by
      ext ⟨x,y,z⟩
      change ((x,(y,z))∈univ.filter _) ↔ _
      rw [mem_filter]
      simp [A,extend_pair]
    rw [eq,card_biUnion]
    · simp
    · intro x _ y _ ne
      apply disjoint_left.mpr
      rintro z hz hz'
      have ex := mem_singleton.mp (mem_product.mp hz).1
      have ey := mem_singleton.mp (mem_product.mp hz').1
      exact ne (ex.symm.trans ey)
  rw [eqn]
  by_cases zero : v=0
  · subst v
    rw [if_pos rfl]
    have each (x : X) : (A x).card=if q (x+u)+q x=a then 4 else 0 := by
      have same (z : F×F) : (q (x+u)+z.1*z.2)+(q x+z.1*z.2)=q (x+u)+q x := by
        have self := ZModModule.add_self (z.1*z.2); linear_combination self
      by_cases h : q (x+u)+q x=a <;> simp [A,same,h,Fintype.card_prod,ZMod.card]
    simp_rw [each]
    rw [←sum_filter]
    simp [derivative_count,Nat.mul_comm]
  · rw [if_neg zero]
    have each (x : X) : (A x).card=2 := pair_flip_count v a _ _ zero
    simp [each,Nat.mul_comm]

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.derivative_count
#print axioms Green53CriticalPairCodimension.complementary
#print axioms Green53CriticalPairCodimension.extend_pair
#print axioms Green53CriticalPairCodimension.pair_flip_count
#print axioms Green53CriticalPairCodimension.extension_derivative
