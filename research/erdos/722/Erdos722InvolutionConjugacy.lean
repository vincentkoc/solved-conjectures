import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-! All fixed-point-free involutions have the same cycle type. Conjugating the
prescribed permutation leaves the proportion of copy-disjoint labels unchanged. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def avoids (D : Finset (Finset X)) (p g : Perm X) : Prop :=
  ∀ A∈D,∀ B∈D,(A.map g.toEmbedding).map p.toEmbedding≠B.map g.toEmbedding

def packingFraction (D : Finset (Finset X)) (p : Perm X) : ℝ :=
  ((univ.filter fun g : Perm X => avoids D p g).card:ℝ)/Fintype.card (Perm X)

omit [Fintype X] [DecidableEq X] in
theorem avoids_iff_disjoint (D : Finset (Finset X)) (p g : Perm X) :
    avoids D p g ↔ Disjoint (D.map g.finsetCongr.toEmbedding)
      ((D.map g.finsetCongr.toEmbedding).map p.finsetCongr.toEmbedding) := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro z hz hm
    obtain ⟨B,b,rfl⟩ := mem_map.mp hz
    obtain ⟨Y,y,eq⟩ := mem_map.mp hm
    obtain ⟨A,a,rfl⟩ := mem_map.mp y
    exact h A a B b eq
  · intro hd A a B b eq
    apply disjoint_left.mp hd (mem_map.mpr ⟨B,b,rfl⟩)
    exact mem_map.mpr ⟨_,mem_map.mpr ⟨A,a,rfl⟩,eq⟩

theorem free_support {p : Perm X} (free : ∀ x,p x≠x) : p.support=univ :=
  eq_univ_of_forall (fun x => Perm.mem_support.mpr (free x))

theorem free_involution_cycle_type {p : Perm X} (square : p^2=1) (free : ∀ x,p x≠x) :
    p.cycleType=Multiset.replicate (Fintype.card X/2) 2 := by
  have shape := Perm.cycleType_of_pow_prime_eq_one square
  have card := Perm.sum_cycleType p
  rw [free_support free,card_univ,shape,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id] at card
  rw [show Fintype.card X/2=p.cycleType.card by omega]
  exact shape

theorem conjugate_free_involutions {p q : Perm X} (ps : p^2=1) (pf : ∀ x,p x≠x)
    (qs : q^2=1) (qf : ∀ x,q x≠x) : IsConj p q :=
  Perm.isConj_iff_cycleType_eq.mpr ((free_involution_cycle_type ps pf).trans (free_involution_cycle_type qs qf).symm)

omit [Fintype X] [DecidableEq X] in
theorem avoids_conjugate (D : Finset (Finset X)) (p c g : Perm X) :
    avoids D (c*p*c⁻¹) (c*g) ↔ avoids D p g := by
  have same (A : Finset X) : (A.map (c*g).toEmbedding).map (c*p*c⁻¹).toEmbedding =
      ((A.map g.toEmbedding).map p.toEmbedding).map c.toEmbedding := by
    simp only [map_map]
    congr 1
    ext x
    simp
  have right (B : Finset X) : B.map (c*g).toEmbedding=(B.map g.toEmbedding).map c.toEmbedding := by
    rw [map_map]; rfl
  constructor
  · intro after A a B b eq
    apply after A a B b
    rw [same,right,eq]
  · intro before A a B b eq
    apply before A a B b
    rw [same,right] at eq
    exact map_inj.mp eq

theorem packing_fraction_conjugate (D : Finset (Finset X)) {p q : Perm X} (iso : IsConj p q) :
    packingFraction D p=packingFraction D q := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp iso
  unfold packingFraction
  congr 2
  apply card_nbij' (fun g => c*g) (fun g => c⁻¹*g)
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _,(avoids_conjugate D p c g).mpr (mem_filter.mp hg).2⟩
  · intro g hg
    refine mem_filter.mpr ⟨mem_univ _,(avoids_conjugate D p c _).mp ?_⟩
    simpa only [mul_inv_cancel_left] using (mem_filter.mp hg).2
  · intro g _;simp
  · intro g _;simp

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem matching_as_shift {p : Perm G} (square : p^2=1) (free : ∀ x,p x≠x) :
    ∃ s : G,orderOf s=2 ∧ IsConj p (Equiv.mulRight s) := by
  have even := Perm.two_dvd_card_support square
  rw [free_support free,card_univ] at even
  obtain ⟨s,order⟩ := exists_prime_orderOf_dvd_card (G:=G) 2 even
  refine ⟨s,order,conjugate_free_involutions square free ?_ ?_⟩
  · have sq : s*s=1 := by simpa only [order,pow_two] using pow_orderOf_eq_one s
    ext x
    change (x*s)*s=x
    rw [mul_assoc,sq,mul_one]
  · have ne : s≠1 := fun h => by simp [h] at order
    exact fun x eq => ne (mul_eq_left.mp eq)

#print axioms avoids
#print axioms packingFraction
#print axioms avoids_iff_disjoint
#print axioms free_support
#print axioms free_involution_cycle_type
#print axioms conjugate_free_involutions
#print axioms avoids_conjugate
#print axioms packing_fraction_conjugate
#print axioms matching_as_shift
end
end Erdos722.PrescribedInvolution
