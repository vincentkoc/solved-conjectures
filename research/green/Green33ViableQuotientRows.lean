import Green33ForcedKernelCells
import Green33KernelRowBudgets
open Finset Green33LayerSlides Green33SlideFloor Green33KernelLaw
open scoped Pointwise BigOperators
namespace Green33RobustKernel
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

def diagonalRows (π : H →+ ZMod m) (T : Finset H) : Finset (ZMod m) :=
  T.image fun a => π a+π a

def viableRows (π : H →+ ZMod m) (T : Finset H) : Finset (ZMod m) :=
  univ.filter fun c => ∃ i ∈ lowerLabels c, (layer π T i + layer π T (c-i)).card=Fintype.card π.ker

omit [Fintype H] in
theorem cross_off_diagonal (π : H →+ ZMod m) (T : Finset H) (h : ZMod m → π.ker) (y : H)
    (off : π y ∉ diagonalRows π T) :
    y ∈ displaced π T h+displaced π T h ↔ y ∈ crossSet π (displaced π T h) := by
  constructor
  · intro hit
    obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp hit
    have ne : π u ≠ π v := by
      intro same
      obtain ⟨a,ha,e⟩ := mem_image.mp hu
      have keep : π u=π a := by rw [← e,map_add,AddMonoidHom.mem_ker.mp (h _).property,add_zero]
      apply off
      apply mem_image.mpr
      refine ⟨a,ha,?_⟩
      rw [←eq,map_add,←same,keep]
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,ne⟩,eq⟩
  · intro hit
    obtain ⟨⟨a,b⟩,p,eq⟩ := mem_image.mp hit
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp p).1
    exact mem_add.mpr ⟨a,ha,b,hb,eq⟩

theorem viable_always_hits (π : H →+ ZMod m) (T : Finset H) (y : H) (viable : π y ∈ viableRows π T) :
    ∀ h, y ∈ displaced π T h+displaced π T h := by
  obtain ⟨i,lo,sz⟩ := (mem_filter.mp viable).2
  have row : π y=i+(π y-i) := by abel
  have all : rowSupport π T y i (π y-i)=univ := by
    apply eq_univ_of_card
    exact (rowSupport_card π T y i _ row).trans sz
  apply (robust_at π T y).mpr
  refine ⟨i,fun t => ?_⟩
  have ne : π y-i ≠ i := fun e => (mem_filter.mp lo).2.ne (congrArg ZMod.val e.symm)
  rw [if_neg ne]
  have hit : -t ∈ rowSupport π T y i (π y-i) := all.symm ▸ mem_univ _
  simpa only [AddSubgroup.coe_neg,←sub_eq_add_neg] using (mem_filter.mp hit).2
#print axioms cross_off_diagonal
#print axioms viable_always_hits

omit [Fintype H] [DecidableEq H] in
theorem occupied_slot_total (π : H →+ ZMod m) (T : Finset H) :
    2*(∑ c : ZMod m, ((singlesRow π T c).card : ℝ)) + (T.image π).card =
      ((T.image π).card : ℝ)^2 := by
  let A := T.image π
  let I := AddMonoidHom.id (ZMod m)
  have occ (c : ZMod m) : (layer π T c).Nonempty ↔ c ∈ A := by
    constructor
    · rintro ⟨a,ha⟩
      exact mem_image.mpr ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    · intro hc
      obtain ⟨a,ha,eq⟩ := mem_image.mp hc
      exact ⟨a,mem_filter.mpr ⟨ha,eq⟩⟩
  have occ' (c : ZMod m) : (layer I A c).Nonempty ↔ c ∈ A := by
    constructor
    · rintro ⟨a,ha⟩
      have h : a=c := (mem_filter.mp ha).2
      exact h ▸ (mem_filter.mp ha).1
    · intro h
      exact ⟨c,mem_filter.mpr ⟨h,rfl⟩⟩
  have eq (c : ZMod m) : singlesRow π T c = singlesRow I A c := by
    ext i
    simp only [singlesRow,mem_filter,occ,occ']
  simp_rw [eq]
  exact singles_slot_total I A (fun _ _ _ _ e => e)
#print axioms occupied_slot_total

end Green33RobustKernel
