import Erdos722MixedSectionDegree

/-! Every circle avoiding infinity has a normalized graph equation. This
identifies the counted points with the intersection of the actual two blocks. -/
namespace Erdos722.OvoidSections
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

theorem ordinary_equation (N : K → K → K) {B : Finset (Label K)} (circleB : circle N B)
    (finiteB : none∉B) : ∃ a b c : K,∀ x y,some (x,y)∈B ↔ N x y+a*x+b*y+c=0 := by
  obtain ⟨_,c,u,v,w,rfl⟩ := circleB
  have nw : w≠0 := fun h ↦ finiteB ((mem_cut ..).mpr (show onPlane N c u v w none from h))
  refine ⟨u/w,v/w,c/w,fun x y ↦ ?_⟩
  rw [mem_cut]
  change (c+u*x+v*y+w*N x y=0) ↔ _
  constructor <;> intro h
  · field_simp
    linear_combination h
  · field_simp at h
    linear_combination h

omit [Fintype K] in
theorem char_two_balance [CharP K 2] (u v : K) : u+v=0 ↔ u=v := by
  constructor
  · intro h
    exact add_right_cancel (b:=v) (h.trans (CharTwo.add_self_eq_zero v).symm)
  · rintro rfl
    exact CharTwo.add_self_eq_zero _

theorem quadratic_equation [CharP K 2] {B : Finset (Label K)} (cb : circle classicalNorm B)
    (finiteB : none∉B) : ∃ a b c : K,∀ x y,some (x,y)∈B ↔ y^2=(x+b)*y+(x^2+(a*x+c)) := by
  obtain ⟨a,b,c,h⟩ := ordinary_equation _ cb finiteB
  refine ⟨a,b,c,fun x y ↦ ?_⟩
  rw [h]
  apply Iff.trans ?_ (char_two_balance _ _)
  unfold classicalNorm
  ring_nf

theorem twisted_equation [CharP K 2] (t : ℕ) {B : Finset (Label K)}
    (cb : circle (titsNorm (iterateFrobenius K 2 t)) B) (finiteB : none∉B) :
    ∃ a b c : K,∀ x y,some (x,y)∈B ↔ y^(2^t)=(x+b)*y+(x^(2^t+2)+(a*x+c)) := by
  obtain ⟨a,b,c,h⟩ := ordinary_equation _ cb finiteB
  refine ⟨a,b,c,fun x y ↦ ?_⟩
  rw [h]
  apply Iff.trans ?_ (char_two_balance _ _)
  simp only [titsNorm,iterateFrobenius_def,pow_add]
  ring_nf

theorem ordinary_intersection [CharP K 2] (t : ℕ) {B C : Finset (Label K)}
    (bc : circle classicalNorm B) (cc : circle (titsNorm (iterateFrobenius K 2 t)) C)
    (bf : none∉B) (cf : none∉C) : (B∩C).card≤2*2^t+4 := by
  classical
  obtain ⟨a,b,c,h⟩ := quadratic_equation bc bf
  obtain ⟨u,v,w,j⟩ := twisted_equation t cc cf
  have inf : none∉B∩C := fun hit ↦ bf (mem_inter.mp hit).1
  rw [←card_eraseNone_of_not_mem inf]
  apply twisted_intersection t a b c u v w
  · intro z hz
    exact (h z.1 z.2).mp (mem_inter.mp (mem_eraseNone.mp hz)).1
  · intro z hz
    exact (j z.1 z.2).mp (mem_inter.mp (mem_eraseNone.mp hz)).2

#print axioms ordinary_equation
#print axioms char_two_balance
#print axioms quadratic_equation
#print axioms twisted_equation
#print axioms ordinary_intersection
end Erdos722.OvoidSections
