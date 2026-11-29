import Green33ForcedDiagonalFibers

/-! An isolated unordered pair in a quotient forces the corresponding
two fibers of an ordinary basis to be additive complements in the kernel. -/
namespace Green33MixedKernel
open Finset Green33ForcedLift Green33DiagonalLift
open scoped Classical Pointwise
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [DecidableEq G] [DecidableEq H]

theorem forced_mixed_covers (π : G →+ H) (A : Finset G) (S : Finset H) (r s : G)
    (full : A+A=univ) (support : ∀ a∈A, π a∈S) (unique : forced S (π r) (π s)) :
    slice π A r + slice π A s = univ := by
  classical
  apply eq_univ_of_forall
  intro u
  have hit : r+s+(u:G) ∈ A+A := by rw [full]; exact mem_univ _
  obtain ⟨x,hx,y,hy,sum⟩ := mem_add.mp hit
  have eq : π x+π y=π r+π s := by
    simpa only [map_add,AddMonoidHom.mem_ker.mp u.property,add_zero] using congrArg π sum
  have ordered : ∃ a∈A, ∃ b∈A, π a=π r ∧ π b=π s ∧ a+b=r+s+(u:G) := by
    rcases unique _ (support x hx) _ (support y hy) eq with ⟨l,h⟩|⟨l,h⟩
    · exact ⟨x,hx,y,hy,l,h,sum⟩
    · exact ⟨y,hy,x,hx,h,l,(add_comm y x).trans sum⟩
  obtain ⟨a,ha,b,hb,l,h,ab⟩ := ordered
  let i : π.ker := ⟨a-r, by show π (a-r)=0; rw [map_sub,l,sub_self]⟩
  let j : π.ker := ⟨b-s, by show π (b-s)=0; rw [map_sub,h,sub_self]⟩
  have ri : r+(i:G)=a := by dsimp only [i]; abel
  have sj : s+(j:G)=b := by dsimp only [j]; abel
  refine mem_add.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ri ▸ ha⟩,
    j,mem_filter.mpr ⟨mem_univ _,sj ▸ hb⟩,?_⟩
  apply Subtype.ext
  change (a-r)+(b-s)=(u:G)
  calc
    _ = (a+b)-(r+s) := by abel
    _ = _ := by rw [ab]; abel

#print axioms forced_mixed_covers
end Green33MixedKernel
