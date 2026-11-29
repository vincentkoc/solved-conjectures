import Erdos722ForbiddenPointGroupPairs
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness

/-! # Presenting every index-four point subgroup by a binary plane quotient -/
namespace Erdos722.IndexFourMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def pulled (g : Gauge d) (K : Subgroup (Perm (Fin (4*2^d)))) : AddSubgroup (Datum d) where
  carrier := {v | pointMap g v∈K}
  zero_mem' := by simp [pointMap_zero]
  add_mem' := by
    intro x y hx hy
    change pointMap g (x+y)∈K
    rw [pointMap_add]
    exact K.mul_mem hx hy
  neg_mem' := by
    intro v hv
    have h : pointMap g (-v)=(pointMap g v)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [←pointMap_add,neg_add_cancel,pointMap_zero]
    change pointMap g (-v)∈K
    rw [h]
    exact K.inv_mem hv

theorem pulled_card (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (K : Subgroup (Perm (Fin (4*2^d)))) (sub : K≤automorphisms (design d hd (cosets g u))) :
    Nat.card (pulled g K)=Nat.card K := by
  let f : pulled g K → K := fun v => ⟨pointMap g v.val,v.prop⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro x y h
    exact Subtype.ext (pointMap_injective g (congrArg Subtype.val h))
  · rintro ⟨p,hp⟩
    obtain ⟨v,rfl⟩ := (centre_points hd g u _).mp (sub hp)
    exact ⟨⟨v,hp⟩,rfl⟩

theorem quotient_plane {X : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Finite X]
    (S : AddSubgroup X) (index : S.index=4) :
    ∃ F : X →+ Fibre,Function.Surjective F ∧ ∀ x,F x=0 ↔ x∈S := by
  let U := AddSubgroup.toZModSubmodule 2 S
  have card : Nat.card (X ⧸ U)=4 := index
  have dim : Module.finrank (ZMod 2) (X ⧸ U)=Module.finrank (ZMod 2) Fibre := by
    apply Nat.pow_right_injective (show 1<Nat.card (ZMod 2) by simp)
    change Nat.card (ZMod 2)^_=Nat.card (ZMod 2)^_
    rw [←Module.natCard_eq_pow_finrank,←Module.natCard_eq_pow_finrank,card]
    simp [Fibre]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq dim
  let F := e.toLinearMap.comp U.mkQ
  refine ⟨F.toAddMonoidHom,e.surjective.comp U.mkQ_surjective,fun x => ?_⟩
  change e (U.mkQ x)=0 ↔ x∈S
  rw [map_eq_zero_iff e e.injective]
  exact Submodule.Quotient.mk_eq_zero U

theorem present_index_four (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (K : Subgroup (Perm (Fin (4*2^d)))) (sub : K≤automorphisms (design d hd (cosets g u)))
    (index : K.relIndex (automorphisms (design d hd (cosets g u)))=4) :
    ∃ L : Datum d →+ Fibre,Function.Surjective L ∧ jointCut g L=K := by
  let S := pulled g K
  have both := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup (Perm (Fin (4*2^d)))) K _ bot_le sub
  rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,index,coset_group_order hd g u] at both
  have pow : Nat.card (Datum d)=4^(d+1) := by simp [Datum,Fibre]
  have eq : S.index=4 := by
    apply Nat.eq_of_mul_eq_mul_left (n:=Nat.card S) Nat.card_pos
    rw [S.card_mul_index,pow,pulled_card hd g u K sub,both]
  obtain ⟨L,onto,test⟩ := quotient_plane S eq
  refine ⟨L,onto,?_⟩
  ext p
  constructor
  · rintro ⟨v,h,rfl⟩
    exact (test v).mp h
  · intro h
    obtain ⟨v,rfl⟩ := (centre_points hd g u _).mp (sub h)
    exact ⟨v,(test v).mpr h,rfl⟩

#print axioms quotient_plane
#print axioms present_index_four
end
end Erdos722.IndexFourMotions
