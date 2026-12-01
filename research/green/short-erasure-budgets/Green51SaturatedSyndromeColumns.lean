import Green51ShortErasureCodeImage

/-! # The nonzero and affine-hyperplane syndrome sets at equality -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51ShortErasureBudgets

variable {n b : ℕ} (H : Fin n → Bits b)

theorem pair_saturation (good : detects H 2) (full : n+1=2^b) :
    ∀ x, (∃ j,H j=x) ↔ x≠0 := by
  classical
  obtain ⟨non,inj⟩ := (detects_two H).mp good
  let f : Fin n → {x : Bits b // x≠0} := fun i => ⟨H i,non i⟩
  have card : Fintype.card {x : Bits b // x≠0}=n := by
    rw [Fintype.card_subtype_compl (fun x : Bits b => x=0)]
    simp [Bits,Fintype.card_fun,ZMod.card,←full]
  have onto : Function.Surjective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => inj (congrArg Subtype.val h),by simpa using card.symm⟩ |>.2
  intro x
  refine ⟨?_,?_⟩
  · rintro ⟨j,rfl⟩; exact non j
  · intro hx
    obtain ⟨j,hj⟩ := onto ⟨x,hx⟩
    exact ⟨j,congrArg Subtype.val hj⟩

theorem triple_flip (good : detects H 3) (full : 2*n=2^b) (j : Fin n) (x : Bits b) :
    (¬∃ i,H i=x) ↔ ∃ k,H k=x+H j := by
  classical
  obtain ⟨two,avoid⟩ := (detects_three H).mp good
  have inj := ((detects_two H).mp two).2
  let f : Bool × Fin n → Bits b := fun p => if p.1 then H p.2+H j else H p.2
  have mono : Function.Injective f := by
    rintro ⟨u,a⟩ ⟨v,c⟩ eq
    cases u <;> cases v <;> simp only [f,Bool.false_eq_true,if_false,if_true] at eq
    · exact Prod.ext rfl (inj eq)
    · exact (avoid c j a eq.symm).elim
    · exact (avoid a j c eq).elim
    · exact Prod.ext rfl (inj (add_right_cancel eq))
  have onto : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨mono,by simpa [Bits,Fintype.card_fun,ZMod.card] using full⟩).2
  constructor
  · intro miss
    obtain ⟨⟨u,i⟩,eq⟩ := onto x
    cases u with
    | false => exact (miss ⟨i,eq⟩).elim
    | true =>
      change H i+H j=x at eq
      exact ⟨i,by rw [←eq,add_assoc,ZModModule.add_self,add_zero]⟩
  · rintro ⟨k,hk⟩ ⟨i,rfl⟩
    exact avoid i j k hk.symm

theorem triple_saturation (positive : 0<n) (good : detects H 3) (full : 2*n=2^b) :
    ∃ U : AddSubgroup (Bits b), (∀ x,x∈U ↔ ¬∃ i,H i=x) ∧
      ∀ j : Fin n,∀ x : Bits b,x∈U ↔ ∃ k,H k=x+H j := by
  let j : Fin n := ⟨0,positive⟩
  have flip := triple_flip H good full
  have non := ((detects_two H).mp ((detects_three H).mp good).1).1
  let U : AddSubgroup (Bits b) := {
    carrier := {x | ¬∃ i,H i=x}
    zero_mem' := by rintro ⟨i,hi⟩;exact non i hi
    add_mem' := by
      intro x y hx hy
      obtain ⟨k,hk⟩ := (flip j x).mp hx
      obtain ⟨i,hi⟩ := (flip k y).mp hy
      apply (flip j (x+y)).mpr
      exact ⟨i,by rw [hi,hk];abel⟩
    neg_mem' := by intro x hx;simpa [ZModModule.neg_eq_self] using hx }
  exact ⟨U,fun _ => Iff.rfl,flip⟩

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.pair_saturation
#print axioms Green51ShortErasureBudgets.triple_flip
#print axioms Green51ShortErasureBudgets.triple_saturation
