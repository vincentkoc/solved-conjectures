import Erdos722InvolutionConjugacy

/-! A uniform relabelling of a fixed involution induces the uniform
distribution on all fixed-point-free involutions of the point set. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def matchingSet (X : Type*) [Fintype X] [DecidableEq X] : Finset (Perm X) :=
  univ.filter fun p => p^2=1 ∧ ∀ x,p x≠x

def matchingFraction (D : Finset (Finset X)) : ℝ :=
  (((matchingSet X).filter fun p => avoids D p 1).card:ℝ)/(matchingSet X).card

theorem matching_mem_conjugate (c p : Perm X) (h : p∈matchingSet X) : c*p*c⁻¹∈matchingSet X := by
  obtain ⟨sq,free⟩ := (mem_filter.mp h).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,?_⟩
  · have e := congrArg (fun z => c*z*c⁻¹) sq
    simpa [pow_two,mul_assoc] using e
  · intro x eq
    apply free (c⁻¹ x)
    have out := congrArg (fun y : X => c.symm y) eq
    simpa using out

theorem matching_relabel_count (D : Finset (Finset X)) (g : Perm X) :
    ((matchingSet X).filter fun p => avoids D p 1).card=((matchingSet X).filter fun p => avoids D p g).card := by
  apply card_nbij' (fun p => g*p*g⁻¹) (fun p => g⁻¹*p*g)
  · intro p hp
    obtain ⟨mem,ok⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨matching_mem_conjugate g p mem,by
      simpa only [mul_one] using (avoids_conjugate D p g 1).mpr ok⟩
  · intro q hq
    obtain ⟨mem,ok⟩ := mem_filter.mp hq
    apply mem_filter.mpr
    refine ⟨by simpa only [inv_inv] using matching_mem_conjugate g⁻¹ q mem,?_⟩
    simpa only [inv_inv,inv_mul_cancel] using (avoids_conjugate D q g⁻¹ g).mpr ok
  · intro p _;simp [mul_assoc]
  · intro q _;simp [mul_assoc]

theorem matching_fraction_eq (D : Finset (Finset X)) {p : Perm X} (sq : p^2=1) (free : ∀ x,p x≠x) :
    matchingFraction D=packingFraction D p := by
  let M := matchingSet X
  let good := M.filter fun q => avoids D q 1
  let cnt := fun q => (univ.filter fun g : Perm X => avoids D q g).card
  let F := Fintype.card (Perm X)
  have fp : 0<(F:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have mp : 0<(M.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,sq,free⟩⟩)
  have uniform (q : Perm X) (hq : q∈M) : cnt q=cnt p := by
    obtain ⟨sq',free'⟩ := (mem_filter.mp hq).2
    have eq := packing_fraction_conjugate D (conjugate_free_involutions sq' free' sq free)
    have cast : (cnt q:ℝ)=(cnt p:ℝ) := (div_left_inj' fp.ne').mp eq
    exact_mod_cast cast
  have rows : ∑ q∈M,cnt q=M.card*cnt p := by rw [sum_congr rfl uniform];simp
  have both : (∑ q∈M,cnt q)=∑ g : Perm X,(M.filter fun q => avoids D q g).card := by
    simp only [cnt,card_filter]
    exact sum_comm
  have cols : (∑ g : Perm X,(M.filter fun q => avoids D q g).card)=F*good.card := by
    rw [sum_congr rfl (fun g _ => (matching_relabel_count D g).symm)]
    simp [F,good,M]
  have product : (M.card:ℝ)*cnt p=(F:ℝ)*good.card := by exact_mod_cast (rows.symm.trans (both.trans cols))
  change (good.card:ℝ)/M.card=(cnt p:ℝ)/F
  apply (div_eq_div_iff mp.ne' fp.ne').mpr
  linarith only [product]

#print axioms matchingSet
#print axioms matchingFraction
#print axioms matching_mem_conjugate
#print axioms matching_relabel_count
#print axioms matching_fraction_eq
end
end Erdos722.PrescribedInvolution
