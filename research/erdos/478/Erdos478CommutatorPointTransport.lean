import Erdos478NormalPrimeRootAction
import Mathlib.GroupTheory.Solvable

/-! A commutator in a doubly transitive group can carry any point to any
other point as soon as there is a third point. -/
namespace Erdos478.SolvableConditioning
open Equiv Function Finset
open scoped Classical commutatorElement
noncomputable section
variable {G Y : Type*} [Group G]

def paired (τ : G →* Perm Y) (H : Subgroup G) : Prop :=
  ∀ a b c d : Y, (a=b ↔ c=d) → ∃ g∈H, τ g a=c ∧ τ g b=d

theorem commutator_transport [Fintype Y] (τ : G →* Perm Y) (H J : Subgroup G)
    (pairs : paired τ H) (three : 2 < Fintype.card Y)
    (closed : ∀ u∈H,∀ v∈H, ⁅u,v⁆ ∈ J) (x y : Y) :
    ∃ g∈J,τ g x=y := by
  by_cases same : x=y
  · exact ⟨1,J.one_mem,by simpa using same⟩
  have small : ({x,y} : Finset Y).card < (univ : Finset Y).card :=
    (card_insert_le ..).trans_lt (by simpa using three)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card small
  have zx : z≠x := fun h => hz (by simp [h])
  have zy : z≠y := fun h => hz (by simp [h])
  obtain ⟨u,uh,uz,ux⟩ := pairs z x z y (by simp [zx,zy])
  obtain ⟨v,vh,vz,_⟩ := pairs z z x x (by simp)
  refine ⟨⁅u,v⁆,closed u uh v vh,?_⟩
  have vu : τ (v*u) z=x := by simp [uz,vz]
  have word : ⁅u,v⁆=(u*v)*(v*u)⁻¹ := by simp [commutatorElement_def,mul_assoc]
  calc
    _ = τ (⁅u,v⁆*(v*u)) z := by rw [map_mul,Perm.mul_apply,vu]
    _ = y := by rw [word,inv_mul_cancel_right]; simp [vz,ux]

theorem divides_transitive_image {I : Type*} [Group I] [Finite I] [Fintype Y]
    (π : G →* I) (ρ : I →* Perm Y) (J : Subgroup G)
    (move : ∀ x y : Y,∃ g∈J, ρ (π g) x=y) (y : Y) :
    Fintype.card Y ∣ Nat.card (J.map π) := by
  let N := J.map π
  let : Fintype N := Fintype.ofFinite N
  let : MulAction N Y := MulAction.compHom Y (ρ.comp N.subtype)
  let : MulAction.IsPretransitive N Y := ⟨fun x z => by
    obtain ⟨g,hg,he⟩ := move x z
    exact ⟨⟨π g,Subgroup.mem_map_of_mem π hg⟩,he⟩⟩
  have o := MulAction.orbit_eq_univ N y
  let : Fintype (MulAction.orbit N y) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer N y) := Fintype.ofFinite _
  have count := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N y
  have sz : Fintype.card (MulAction.orbit N y)=Fintype.card Y := by
    exact Fintype.card_congr ((Equiv.setCongr o).trans (Equiv.Set.univ Y))
  rw [sz] at count
  exact ⟨_,(Nat.card_eq_fintype_card (α:=N)).trans count.symm⟩

#print axioms paired
#print axioms commutator_transport
#print axioms divides_transitive_image
end
end Erdos478.SolvableConditioning
