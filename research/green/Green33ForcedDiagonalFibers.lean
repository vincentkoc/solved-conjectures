import Green33ForcedLiftFibers

/-! For a quotient support with isolated doubles, every occupied fiber over
a seed label must cover the whole kernel using two sums within that fiber. -/
namespace Green33DiagonalLift
open Finset Green33ForcedLift
open scoped Classical Pointwise
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]

noncomputable def slice (π : G →+ H) (A : Finset G) (r : G) : Finset π.ker :=
  univ.filter fun z => r+(z:G)∈A

omit [Fintype H] in
theorem slice_card (π : G →+ H) (A : Finset G) (r : G) :
    (slice π A r).card=(part π A (π r)).card := by
  apply card_bij (fun (z:π.ker) _ => r+(z:G))
  · intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).2,by simp [AddMonoidHom.mem_ker.mp z.property]⟩
  · intro a _ b _ eq
    exact Subtype.ext (add_left_cancel eq)
  · intro a ha
    obtain ⟨mem,same⟩ := mem_filter.mp ha
    let z : π.ker := ⟨a-r,by show π (a-r)=0; rw [map_sub,same,sub_self]⟩
    have eq : r+(z:G)=a := by dsimp only [z];abel
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,eq ▸ mem⟩,eq⟩

omit [Fintype H] in
theorem forced_diagonal_covers (π : G →+ H) (A : Finset G) (S : Finset H) (r : G)
    (full : A+A=univ) (support : ∀ a∈A, π a∈S) (unique : forced S (π r) (π r)) :
    slice π A r+slice π A r=univ := by
  apply eq_univ_of_forall
  intro u
  have hit : r+r+(u:G)∈A+A := by rw [full];exact mem_univ _
  obtain ⟨a,ha,b,hb,sum⟩ := mem_add.mp hit
  have eq : π a+π b=π r+π r := by
    simpa only [map_add,AddMonoidHom.mem_ker.mp u.property,add_zero] using congrArg π sum
  have both : π a=π r ∧ π b=π r := (unique _ (support _ ha) _ (support _ hb) eq).elim id id
  let x : π.ker := ⟨a-r,by show π (a-r)=0;rw [map_sub,both.1,sub_self]⟩
  let y : π.ker := ⟨b-r,by show π (b-r)=0;rw [map_sub,both.2,sub_self]⟩
  have ex : r+(x:G)=a := by dsimp only [x];abel
  have ey : r+(y:G)=b := by dsimp only [y];abel
  refine mem_add.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ex ▸ ha⟩,y,mem_filter.mpr ⟨mem_univ _,ey ▸ hb⟩,?_⟩
  apply Subtype.ext
  change (a-r)+(b-r)=(u:G)
  calc
    _ = (a+b)-(r+r) := by abel
    _ = _ := by rw [sum];abel

/-- A common two-basis in every seed fiber covers the extension, including
when the quotient map has no additive section. -/
theorem copy_kernel_basis (π : G →+ H) (onto : Function.Surjective π) (S : Finset H)
    (cover : S+S=univ) (B : Finset π.ker) (full : B+B=univ) :
    ∃ A : Finset G, A+A=univ ∧ (∀ a∈A, π a∈S) ∧ A.card=S.card*B.card := by
  choose rep sectionEq using onto
  let mix (v : H × π.ker) : G := rep v.1+(v.2:G)
  have project (v : H × π.ker) : π (mix v)=v.1 := by
    dsimp only [mix];rw [map_add,sectionEq,AddMonoidHom.mem_ker.mp v.2.property,add_zero]
  let A := (S ×ˢ B).image mix
  have inside (a : H) (ha : a∈S) (u : π.ker) (hu : u∈B) : mix (a,u)∈A :=
    mem_image_of_mem _ (mem_product.mpr ⟨ha,hu⟩)
  have inj : Function.Injective mix := by
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    have same : a=b := (project (a,u)).symm.trans ((congrArg π h).trans (project (b,v)))
    subst b
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  refine ⟨A,eq_univ_of_forall ?_,?_,by simp [A,card_image_of_injective _ inj]⟩
  · intro z
    have label : π z∈S+S := by rw [cover];exact mem_univ _
    obtain ⟨a,ha,b,hb,sum⟩ := mem_add.mp label
    let rem : π.ker := ⟨z-(rep a+rep b),by
      show π (z-(rep a+rep b))=0
      rw [map_sub,map_add,sectionEq,sectionEq,sum,sub_self]⟩
    have hrem : rem∈B+B := by rw [full];exact mem_univ _
    obtain ⟨u,hu,v,hv,uv⟩ := mem_add.mp hrem
    refine mem_add.mpr ⟨_,inside a ha u hu,_,inside b hb v hv,?_⟩
    calc
      mix (a,u)+mix (b,v) = rep a+rep b+((u+v:π.ker):G) := by dsimp [mix];abel
      _ = z := by rw [uv];dsimp only [rem];abel
  · intro a ha
    obtain ⟨v,mem,rfl⟩ := mem_image.mp ha
    exact (project v).symm ▸ (mem_product.mp mem).1

#print axioms slice_card
#print axioms forced_diagonal_covers
#print axioms copy_kernel_basis
end Green33DiagonalLift
