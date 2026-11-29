import Green51ReciprocalDifferences
import Green51CompleteAxisSeeds

/-! # Surjective reciprocal differences on a set of tagged field fibres -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset Green51SparseRootExamples
open scoped Classical Pointwise

variable {K T : Type*} [Field K] [Module (ZMod 2) K] [Fintype K] [DecidableEq K]
variable [AddCommGroup T] [Module (ZMod 2) T] [Fintype T] [DecidableEq T]

def tagScale (s : K) (a b t : T) : K :=
  if t=a then 1 else if t=b then s else 1+s

omit [Fintype K] [Fintype T] [DecidableEq K] [Module (ZMod 2) T] [AddCommGroup T] in
theorem tagged_scale_ne {s : K} (ns : s≠0) (no : s≠1) (a b t : T) : tagScale s a b t≠0 := by
  have sum : 1+s≠0 := by rw [ne_eq,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self]; exact no.symm
  simp only [tagScale]; split_ifs <;> first | exact one_ne_zero | exact ns | exact sum

def reciprocalTag (L : Finset T) (s : K) (a b : T) (p : K×T) : K :=
  if p.2∈L then 0 else tagScale s a b p.2 / p.1

theorem tag_complete {L R : Finset T} (left : L.Nonempty) (sep : Disjoint L R)
    (cross : ∀ t : T, t≠0 → t∈L+R) {a b c : T}
    (ha : a∈R) (hb : b∈R) (hc : c∈R) (ab : a≠b) (ca : c≠a) (cb : c≠b)
    {s : K} (ns : s≠0) (no : s≠1) :
    CompleteOn ((univ : Finset K) ×ˢ (L∪R)) (reciprocalTag L s a b) := by
  have outside {t : T} (hr : t∈R) : t∉L := fun h => disjoint_left.mp sep h hr
  have inside₁ (x : K) {t : T} (h : t∈L) : (x,t)∈(univ : Finset K)×ˢ(L∪R) :=
    mem_product.mpr ⟨mem_univ _,mem_union_left _ h⟩
  have inside₂ (x : K) {t : T} (h : t∈R) : (x,t)∈(univ : Finset K)×ˢ(L∪R) :=
    mem_product.mpr ⟨mem_univ _,mem_union_right _ h⟩
  rintro ⟨y,t⟩ nz v
  by_cases moved : t=0
  · subst t
    have ny : y≠0 := fun e => nz (Prod.ext e rfl)
    by_cases z : v=0
    · obtain ⟨l,hl⟩ := left
      refine ⟨(0,l),inside₁ _ hl,?_,?_⟩
      · simpa using inside₁ y hl
      · simp [reciprocalTag,hl,z]
    obtain ⟨u,choices,x,hx⟩ := three_derivatives ns no z ny
    have partner (w : T) (hw : w∈R) (he : tagScale s a b w=u) :
        ∃ p∈(univ : Finset K)×ˢ(L∪R), p+(y,0)∈(univ : Finset K)×ˢ(L∪R) ∧
          reciprocalTag L s a b p+reciprocalTag L s a b (p+(y,0))=v := by
      refine ⟨(x,w),inside₂ _ hw,?_,?_⟩
      · simpa using inside₂ (x+y) hw
      · simpa [reciprocalTag,outside hw,he] using hx
    rcases choices with rfl|rfl|rfl
    · exact partner a ha (by simp [tagScale])
    · exact partner b hb (by simp [tagScale,ab.symm])
    · exact partner c hc (by simp [tagScale,ca,cb])
  · obtain ⟨l,hl,r,hr,eq⟩ := mem_add.mp (cross t moved)
    have shift : l+t=r := by rw [←eq,←add_assoc,ZModModule.add_self,zero_add]
    let u := tagScale s a b r
    have nonzero : u≠0 := tagged_scale_ne ns no a b r
    have inv : u/(u/v)=v := by by_cases h : v=0 <;> simp [h,nonzero]
    refine ⟨(u/v+y,l),inside₁ _ hl,?_,?_⟩
    · simpa [shift,add_assoc,ZModModule.add_self] using inside₂ (u/v) hr
    · simpa [reciprocalTag,shift,hl,outside hr,add_assoc,ZModModule.add_self,u] using inv

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.tagScale
#print axioms Green51ReciprocalLabels.tagged_scale_ne
#print axioms Green51ReciprocalLabels.reciprocalTag
#print axioms Green51ReciprocalLabels.tag_complete
