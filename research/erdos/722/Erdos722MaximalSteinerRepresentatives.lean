import Erdos722MaximalPointGroupCounts

/-! # Pairwise nonisomorphic Steiner systems with the maximal fixed-path point group -/
namespace Erdos722.MaximalMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint PathTransport
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- Representatives of every maximal fixed-path class, on the original finite carrier. -/
theorem maximal_designs (d : ℕ) (hd : 3≤d) :
    ∃ A : Finset (Finset (Finset (Fin (4*2^d)))),
      A.card=6^(2^d-1)*4^(blockNumber (2^d)+d+1-2^d) ∧
      (∀ D∈A, D.IsBlockDesign 3 4 ∧ (binaryIncidence D).rank+(d+1)=4*2^d ∧
        Nat.card (automorphisms D)=4^(d+1)) ∧
      ∀ D∈A, ∀ E∈A, Isomorphic D E → D=E := by
  let C := maximalClasses d hd
  have reps (c : C) : ∃ a : AllFillings d, fillingClass d hd a=c.val := by
    obtain ⟨a,_,eq⟩ := mem_image.mp c.prop
    exact ⟨a,eq⟩
  let f (c : C) := design d hd (reps c).choose
  have tag (c : C) : classOf (f c)=c.val := (reps c).choose_spec
  have inj : Function.Injective f := fun c e h => Subtype.ext ((tag c).symm.trans ((congrArg classOf h).trans (tag e)))
  let A := univ.image f
  refine ⟨A,?_,?_,?_⟩
  · change (univ.image f).card=_
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,maximal_class_count]
  · intro D h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    have mem : fillingClass d hd (reps c).choose ∈ maximalClasses d hd := (reps c).choose_spec.symm ▸ c.prop
    exact ⟨(design_rank d hd _).1,(design_rank d hd _).2,(maximal_membership hd _).mp mem⟩
  · intro D h E k iso
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    obtain ⟨e,_,rfl⟩ := mem_image.mp k
    have eq : c=e := Subtype.ext ((tag c).symm.trans ((class_eq_iff.mpr iso).trans (tag e)))
    exact congrArg f eq

#print axioms maximal_designs
end
end Erdos722.MaximalMotions
