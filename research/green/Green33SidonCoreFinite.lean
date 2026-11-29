import Green33SidonCoreDifferences
import Green33SidonLayerRepairs

/-! A finite lower bound for the number of labels outside an arbitrary Sidon subset. -/
namespace Green33SidonCore
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem insert_sums (A : Finset G) (u : G) :
    insert u A + insert u A = (A+A)∪(insert u A).image (u+·) := by
  ext z
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp h
    rcases mem_insert.mp ha with rfl|ha
    · exact mem_union_right _ (mem_image.mpr ⟨b,hb,eq⟩)
    · rcases mem_insert.mp hb with rfl|hb
      · exact mem_union_right _ (mem_image.mpr ⟨a,by assumption,(add_comm _ _).trans eq⟩)
      · exact mem_union_left _ (mem_add.mpr ⟨a,ha,b,hb,eq⟩)
  · rintro h
    rcases mem_union.mp h with old|new
    · obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp old
      exact mem_add.mpr ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,eq⟩
    · obtain ⟨a,ha,eq⟩ := mem_image.mp new
      exact mem_add.mpr ⟨u,mem_insert_self u A,a,ha,eq⟩

private theorem sum_charge (I A : Finset G) (sub : I⊆A) (u : G) (fresh : u∉A) :
    (insert u A + insert u A).card+((insert u A).filter fun a=>u+a∈I+I).card ≤
      (A+A).card+A.card+1 := by
  let L := (insert u A).filter fun a=>u+a∈I+I
  let R := (insert u A).image (u+·)
  have inj : Function.Injective (u+·) := fun _ _ eq => add_left_cancel eq
  have fit : L.image (u+·)⊆(A+A)∩R := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have hit := (mem_filter.mp ha).2
    obtain ⟨i,hi,j,hj,eq⟩ := mem_add.mp hit
    exact mem_inter.mpr ⟨mem_add.mpr ⟨i,sub hi,j,sub hj,eq⟩,
      mem_image_of_mem _ (mem_filter.mp ha).1⟩
  have bound := card_le_card fit
  rw [card_image_of_injective _ inj] at bound
  have cr : R.card=A.card+1 := (card_image_of_injective _ inj).trans (card_insert_of_notMem fresh)
  have balance := card_union_add_card_inter (A+A) R
  rw [insert_sums]
  change ((A+A)∪R).card+L.card≤_
  omega

private theorem visible_base (I : Finset G) : visible I ∅=I-I := by
  ext z
  simp only [visible,union_empty,biUnion_empty,mem_biUnion,backward,mem_image,mem_sub]
  constructor
  · rintro ⟨b,hb,a,ha,eq⟩
    exact ⟨a,ha,b,hb,eq⟩
  · rintro ⟨a,ha,b,hb,eq⟩
    exact ⟨b,hb,a,ha,eq⟩

variable [Fintype G]

private theorem difference_budget (I U : Finset G) (si : IsSidon (I : Set G)) (ne : I.Nonempty)
    (disj : Disjoint I U) :
    let k := (I∪U).card
    4*((I∪U)+(I∪U)).card+k^2+U.card+1 ≤ (visible I U).card+2*U.card^2+I.card+2*k*(k+1) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [union_empty,card_empty,visible_base]
    have sums := Green33SidonLayerRepairs.sum_upper I
    have dif := Green33ReflectedLayers.sidon_difference_size si ne
    have eq : (I-I).card+I.card=I.card^2+1 := by
      exact_mod_cast (show ((I-I).card:ℝ)+I.card=(I.card:ℝ)^2+1 by linarith)
    nlinarith
  | @insert u U hu ih =>
    have old : Disjoint I U := disj.mono_right (subset_insert _ _)
    have ni : u∉I := fun h => (Finset.disjoint_left.mp disj h) (mem_insert_self ..)
    have fresh : u∉I∪U := by simpa only [mem_union,not_or] using And.intro ni hu
    have prev := ih old
    dsimp only at prev ⊢
    have vis := visible_insert I U si u fresh
    have cost := sum_charge I (I∪U) (subset_union_left) u fresh
    rw [union_insert,card_insert_of_notMem fresh,card_insert_of_notMem hu]
    have size := card_union_of_disjoint old
    nlinarith only [prev,vis,cost,size,congrArg (·*I.card) size,congrArg (·*U.card) size]

/-- Write k for the size of A, s for the number of labels outside I, and h for
the uncovered residues. Every nonempty Sidon subset I of A satisfies
3|G|+1 ≤ k²+3k+2s(s−1)+4h. The additive form below avoids truncated subtraction. -/
theorem finite_holes (A I : Finset G) (si : IsSidon (I : Set G)) (ne : I.Nonempty) (inside : I⊆A) :
    3*Fintype.card G+1+2*(A\I).card≤A.card^2+3*A.card+2*(A\I).card^2+4*(univ\(A+A)).card := by
  let U := A\I
  have d : Disjoint I U := disjoint_sdiff_self_right
  have full : I∪U=A := union_sdiff_of_subset inside
  have cut := difference_budget I U si ne d
  dsimp only at cut
  rw [full] at cut
  have size := card_union_of_disjoint d
  rw [full] at size
  have cap := card_le_univ (visible I U)
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have bound := card_le_univ (A+A)
  have hh : Fintype.card G=Fintype.card G-(A+A).card+(A+A).card := by omega
  change 3*Fintype.card G+1+2*U.card≤_
  change _≤A.card^2+3*A.card+2*U.card^2+4*(Fintype.card G-(A+A).card)
  nlinarith only [cut,size,cap,hh]

#print axioms finite_holes
end Green33SidonCore
