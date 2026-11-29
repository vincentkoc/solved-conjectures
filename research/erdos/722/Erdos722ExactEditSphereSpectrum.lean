import Erdos722IntermediatePointOrders
import Erdos722ExactEditPadding

/-! # Exact full point-group spectrum on every transversal edit sphere -/
namespace Erdos722.EditSpectrum
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

/-- The metric counts changed labelled transversal Latin tables. The group acts
on the whole point set. A radius above the number of base blocks gives an empty sphere. -/
theorem sphere_spectrum (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) (k m : ℕ) :
    (∃ b : AllFillings d,(changed a b).card=k ∧ Nat.card (automorphisms (design d hd b))=m) ↔
    k≤(cubeRule d).blocks.card ∧ ∃ j,2*(d+1-3*k)≤j ∧ j≤2*(d+1) ∧ m=2^j := by
  constructor
  · rintro ⟨b,rfl,rfl⟩
    have cap := (changed a b).card_le_univ
    obtain ⟨j,hi,pow⟩ := motion_order_power hd b
    rw [motion_group_order] at pow
    have lower := budget_lower hd maximal (le_refl (changed a b).card)
    rw [pow,show 4=2^2 by decide,←pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2)] at lower
    exact ⟨by simpa using cap,j,lower,hi,pow⟩
  · rintro ⟨cap,j,low,high,rfl⟩
    obtain ⟨b,dist,pow⟩ := attain_in_ball hd a maximal k j low high
    obtain ⟨c,hc,eq⟩ := pad_to_distance hd a b dist cap
    exact ⟨c,hc,by rw [←motion_group_order,eq,motion_group_order,pow]⟩

/-- Least distance from an arbitrary maximal centre to the stratum of full group order 2^j. -/
theorem nearest_order (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) {j : ℕ} (hi : j≤2*(d+1)) :
    IsLeast {k : ℕ | ∃ b : AllFillings d,(changed a b).card=k ∧
      Nat.card (automorphisms (design d hd b))=2^j} ((2*(d+1)-j+5)/6) := by
  let k := (2*(d+1)-j+5)/6
  have lower {r : ℕ} (b : AllFillings d) (dist : (changed a b).card=r)
      (pow : Nat.card (automorphisms (design d hd b))=2^j) : k≤r := by
    have bound := budget_lower hd maximal dist.le
    rw [pow,show 4=2^2 by decide,←pow_mul,Nat.pow_le_pow_iff_right (by decide : 1<2)] at bound
    dsimp [k]
    omega
  obtain ⟨b,dist,pow⟩ := attain_in_ball hd a maximal k j (by dsimp [k];omega) hi
  exact ⟨⟨b,le_antisymm dist (lower b rfl pow),pow⟩,fun _ ⟨c,hc,p⟩ => lower c hc p⟩

/-- Exact realization in the canonical host design predicate at the fixed binary rank. -/
theorem design_sphere_spectrum (d : ℕ) (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) (k m : ℕ) :
    (∃ b : AllFillings d,(changed a b).card=k ∧ (design d hd b).IsBlockDesign 3 4 ∧
      (binaryIncidence (design d hd b)).rank+(d+1)=4*2^d ∧ Nat.card (automorphisms (design d hd b))=m) ↔
    k≤(cubeRule d).blocks.card ∧ ∃ j,2*(d+1-3*k)≤j ∧ j≤2*(d+1) ∧ m=2^j := by
  rw [←sphere_spectrum hd a maximal k m]
  constructor
  · rintro ⟨b,h,_,_,pow⟩
    exact ⟨b,h,pow⟩
  · rintro ⟨b,h,pow⟩
    exact ⟨b,h,(design_rank d hd _).1,(design_rank d hd _).2,pow⟩

#print axioms sphere_spectrum
#print axioms nearest_order
#print axioms design_sphere_spectrum
end
end Erdos722.EditSpectrum
