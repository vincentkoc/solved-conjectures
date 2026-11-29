import Green33ForcedMixedQuotientRows

/-! Assemble different finite sets in quotient fibers. Full mixed sum rows
can be chosen separately for each target class, including in a nonsplit extension. -/
namespace Green33MixedKernel
open Finset Green33ForcedLift Green33DiagonalLift
open scoped Classical Pointwise
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

theorem assemble_family (π : G →+ H) (onto : Function.Surjective π) (F : H → Finset π.ker)
    (covers : ∀ z, ∃ i j, i+j=z ∧ F i+F j=univ) :
    ∃ A : Finset G, A+A=univ ∧ (∀ a∈A, (F (π a)).Nonempty) ∧ A.card=∑ i,(F i).card := by
  classical
  choose rep sectionEq using onto
  let A : Finset G := univ.filter fun x=>∃ k∈F (π x),rep (π x)+(k:G)=x
  have label (i : H) (k : π.ker) : π (rep i+(k:G))=i := by
    rw [map_add,sectionEq,AddMonoidHom.mem_ker.mp k.property,add_zero]
  have member (i : H) (k : π.ker) : rep i+(k:G)∈A ↔ k∈F i := by
    simp only [A,mem_filter,mem_univ,true_and,label]
    constructor
    · rintro ⟨l,hl,eq⟩
      exact (Subtype.ext (add_left_cancel eq) : l=k) ▸ hl
    · intro hk; exact ⟨k,hk,rfl⟩
  have size (i : H) : (part π A i).card=(F i).card := by
    have eq : slice π A (rep i)=F i := by
      ext k
      simpa only [Green33DiagonalLift.slice,mem_filter,mem_univ,true_and] using member i k
    rw [←eq,slice_card,sectionEq]
  refine ⟨A,eq_univ_of_forall ?_,?_,by rw [←part_sum π A]; simp only [size]⟩
  · intro x
    obtain ⟨i,j,ij,full⟩ := covers (π x)
    let rem : π.ker := ⟨x-(rep i+rep j), by
      show π (x-(rep i+rep j))=0
      rw [map_sub,map_add,sectionEq,sectionEq,ij,sub_self]⟩
    have hit : rem ∈ F i+F j := by rw [full]; exact mem_univ _
    obtain ⟨u,hu,v,hv,uv⟩ := mem_add.mp hit
    refine mem_add.mpr ⟨_,(member i u).mpr hu,_,(member j v).mpr hv,?_⟩
    calc
      _ = rep i+rep j+((u+v:π.ker):G) := by dsimp; abel
      _ = x := by rw [uv]; dsimp only [rem]; abel
  · intro a ha
    obtain ⟨k,hk,_⟩ := (mem_filter.mp ha).2
    exact ⟨k,hk⟩

#print axioms assemble_family
end Green33MixedKernel
