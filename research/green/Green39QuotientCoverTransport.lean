import Green39TerminalSourceScope

/-! # Transport of the ordinary covering number across group isomorphisms -/

open Finset Green39ListExpansionMinimum Green39TerminalQuotientCost Green39TerminalSourceScope
open scoped Classical Pointwise

namespace Green39QuotientCoverTransport

variable {G Q : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype Q] [AddCommGroup Q] [DecidableEq Q]

theorem image_bound (f : G →+ Q) (surj : Function.Surjective f) (A : Finset G) (ne : A.Nonempty) :
    minimum 0 0 (A.image f) ≤ minimum 0 0 A := by
  obtain ⟨T,cap,full⟩ := (ordinary (k:=0) ne (Nat.zero_le _)).mp (le_refl (minimum 0 0 A))
  apply (ordinary (k:=0) (ne.image _) (Nat.zero_le _)).mpr
  refine ⟨T.image f,card_image_le.trans cap,?_⟩
  apply eq_univ_of_forall
  intro z
  obtain ⟨x,rfl⟩ := surj z
  obtain ⟨a,ha,t,ht,e⟩ := mem_add.mp (show x∈A+T from full.symm ▸ mem_univ _)
  exact mem_add.mpr ⟨f a,mem_image_of_mem _ ha,f t,mem_image_of_mem _ ht,(map_add f a t).symm.trans (congrArg f e)⟩

theorem equiv (e : G ≃+ Q) (A : Finset G) (ne : A.Nonempty) :
    minimum 0 0 (A.image e)=minimum 0 0 A := by
  apply le_antisymm (image_bound e.toAddMonoidHom e.surjective A ne)
  have back := image_bound e.symm.toAddMonoidHom e.symm.surjective (A.image e) (ne.image _)
  simpa [image_image,Function.comp_def] using back

omit [DecidableEq G] in
theorem quotient (f : G →+ Q) (surj : Function.Surjective f) (A : Finset G) (ne : A.Nonempty) :
    quotientCost A f.ker=Nat.card f.ker*minimum 0 0 (A.image f) := by
  let : DecidablePred (fun x => x∈f.ker) := fun _ => Classical.propDecidable _
  let e := QuotientAddGroup.quotientKerEquivOfSurjective f surj
  let π := QuotientAddGroup.mk' f.ker
  have eq : (A.image π).image e=A.image f := by
    rw [image_image]
    rfl
  have same := equiv e (A.image π) (ne.image _)
  rw [eq] at same
  exact congrArg (Nat.card f.ker*·) same.symm

theorem positive (A : Finset G) (ne : A.Nonempty) : 0 < minimum 0 0 A := by
  by_contra! z
  obtain ⟨T,size,cov⟩ := (ordinary (k:=0) ne (Nat.zero_le _)).mp z
  have empty : T=∅ := card_eq_zero.mp (Nat.le_zero.mp size)
  have hit : (0:G)∈A+T := cov.symm ▸ mem_univ _
  simp [empty] at hit

#print axioms image_bound
#print axioms equiv
#print axioms quotient
#print axioms positive

end Green39QuotientCoverTransport
