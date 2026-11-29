import Green51MatchingProfiles

/-! # Pairing every binary displacement to count maps missing a derivative value -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51MatchingProfiles Finset
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def missValue (W : Type*) [Fintype W] [DecidableEq W] (a : V) :=
  univ.filter fun f : W → V => ∀ w, f w≠a

noncomputable def missDerivative (u : W) (a : V) :=
  univ.filter fun f : W → V => ∀ w, f w+f (w+u)≠a

omit [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup V] [Module (ZMod 2) V] in
theorem absent_value_bound (a : V) :
    (missValue W a).card≤(Fintype.card V-1)^(Fintype.card W) := by
  classical
  let enc (f : missValue W a) (w : W) : {v : V // v≠a} := ⟨f.val w,(mem_filter.mp f.property).2 w⟩
  have inj : Function.Injective enc := by
    intro f g eq
    exact Subtype.ext (funext fun w => congrArg Subtype.val (congrFun eq w))
  simpa [Fintype.card_subtype_compl] using Fintype.card_le_of_injective enc inj

omit [Module (ZMod 2) V] in
theorem derivative_bound (u : W) (hu : u≠0) (a : V) :
    (missDerivative u a).card≤(Fintype.card V*(Fintype.card V-1))^(Fintype.card W/2) := by
  classical
  obtain ⟨D,e,base⟩ := direction_chart u hu
  have size := Fintype.card_congr e.toEquiv
  rw [Fintype.card_prod,ZMod.card] at size
  have half : Fintype.card W/2=Fintype.card D := by omega
  have pair (d : D) : e.symm (d,0)+u=e.symm (d,1) := e.injective (by rw [map_add,base,e.apply_symm_apply,e.apply_symm_apply]; simp)
  let enc (f : missDerivative u a) (d : D) : V × {v : V // v≠a} :=
    (f.val (e.symm (d,0)),⟨f.val (e.symm (d,0))+f.val (e.symm (d,1)),by
      rw [←pair]; exact (mem_filter.mp f.property).2 _⟩)
  have inj : Function.Injective enc := by
    intro f g eq
    apply Subtype.ext
    funext w
    obtain ⟨⟨d,b⟩,rfl⟩ := e.symm.surjective w
    have row := congrFun eq d
    have h₀ : f.val (e.symm (d,0))=g.val (e.symm (d,0)) := congrArg Prod.fst row
    rcases (show ∀ b:ZMod 2, b=0 ∨ b=1 by decide) b with rfl|rfl
    · exact h₀
    · have h : f.val (e.symm (d,0))+f.val (e.symm (d,1))=g.val (e.symm (d,0))+g.val (e.symm (d,1)) :=
        congrArg (fun p => p.2.val) row
      rw [h₀] at h
      exact add_left_cancel h
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_subtype_compl,half,
    Fintype.card_subtype_eq] using Fintype.card_le_of_injective enc inj

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.missValue
#print axioms Green51ExceptionalRoots.missDerivative
#print axioms Green51ExceptionalRoots.absent_value_bound
#print axioms Green51ExceptionalRoots.derivative_bound
