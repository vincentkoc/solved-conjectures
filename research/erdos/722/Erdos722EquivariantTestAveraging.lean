import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Average the number of tested members of a marked subset over a
finite transitive family of group translates. -/
namespace Erdos722.CircleTestDistance
open Finset
open scoped Classical
variable {α G : Type*} [DecidableEq α] [Group G] [Fintype G]
variable (D : Finset α) (act : G → α → α)

noncomputable def fiberSize (x y : α) := (univ.filter fun g : G ↦ act g x=y).card

theorem uniform_fibers (mul : ∀ h g x,act (h*g) x=act h (act g x)) (one : ∀ x,act 1 x=x)
    (trans : ∀ y∈D,∀ z∈D,∃ h,act h y=z) (x y : α) (hy : y∈D) (z : α) (hz : z∈D) :
    fiberSize act x y=fiberSize act x z := by
  obtain ⟨h,eq⟩ := trans y hy z hz
  have inv : act h⁻¹ z=y := by rw [←eq,←mul,inv_mul_cancel,one]
  apply card_bij' (fun g _ ↦ h*g) (fun g _ ↦ h⁻¹*g)
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,by rw [mul,(mem_filter.mp hg).2,eq]⟩
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,by rw [mul,(mem_filter.mp hg).2,inv]⟩
  · intro g _;exact inv_mul_cancel_left h g
  · intro g _;exact mul_inv_cancel_left h g

omit [Group G] in
theorem fiber_balance (stable : ∀ g x,x∈D → act g x∈D)
    (flat : ∀ x∈D,∀ y∈D,∀ z∈D,fiberSize act x y=fiberSize act x z)
    {x y : α} (hx : x∈D) (hy : y∈D) : D.card*fiberSize act x y=Fintype.card G := by
  calc
    _ = ∑ z∈D,fiberSize act x y := by simp
    _ = ∑ z∈D,fiberSize act x z := sum_congr rfl fun z hz ↦ flat x hx y hy z hz
    _ = _ := by simpa only [fiberSize,card_univ] using (card_eq_sum_card_fiberwise
      (s:=univ) (t:=D) (f:=fun g : G ↦ act g x) (fun g _ ↦ stable g x hx)).symm

noncomputable def overlap (A B : Finset α) (g : G) := (A.filter (fun x ↦ act g x∈B)).card

omit [Group G] in
theorem translate_mean (balance : ∀ x∈D,∀ y∈D,D.card*fiberSize act x y=Fintype.card G)
    {A B : Finset α} (ha : A⊆D) (hb : B⊆D) :
    D.card*(∑ g : G,overlap act A B g)=Fintype.card G*A.card*B.card := by
  have row (x : α) (hx : x∈A) : D.card*(univ.filter fun g : G ↦ act g x∈B).card=Fintype.card G*B.card := by
    rw [←sum_card_fiberwise_eq_card_filter univ B (fun g : G ↦ act g x),mul_sum]
    calc
      _ = ∑ _y∈B,Fintype.card G := sum_congr rfl fun y hy ↦ balance x (ha hx) y (hb hy)
      _ = _ := by simp [Nat.mul_comm]
  have eq : (∑ g : G,overlap act A B g)=∑ x∈A,(univ.filter fun g : G ↦ act g x∈B).card := by
    simp only [overlap,card_filter]
    exact sum_comm
  rw [eq,mul_sum]
  calc
    _ = ∑ _x∈A,Fintype.card G*B.card := sum_congr rfl fun x hx ↦ row x hx
    _ = _ := by simp [Nat.mul_comm,Nat.mul_left_comm]

theorem hit_orbit (balance : ∀ x∈D,∀ y∈D,D.card*fiberSize act x y=Fintype.card G)
    {A B : Finset α} (ha : A⊆D) (hb : B⊆D) (hit : ∀ g : G,0<overlap act A B g) : D.card≤A.card*B.card := by
  have low : Fintype.card G≤∑ g : G,overlap act A B g := by
    simpa using (sum_le_sum fun g (_ : g∈(univ : Finset G)) ↦ (show 1≤overlap act A B g from hit g))
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=G))
  calc
    _ = D.card*Fintype.card G := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ low
    _ = _ := (translate_mean D act balance ha hb).trans (Nat.mul_assoc ..)

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.fiberSize
#print axioms Erdos722.CircleTestDistance.uniform_fibers
#print axioms Erdos722.CircleTestDistance.fiber_balance
#print axioms Erdos722.CircleTestDistance.overlap
#print axioms Erdos722.CircleTestDistance.translate_mean
#print axioms Erdos722.CircleTestDistance.hit_orbit
