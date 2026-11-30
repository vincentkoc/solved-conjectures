import Green16DifferenceFibreCubes
import Green16TrivialWeightedProfiles

/-! # Removing the repeated-coordinate ambiguity in arbitrary integer sets -/

namespace Green16ZhaoDistinctTotals

open Finset Green16DifferenceFibreCubes Green16TrivialWeightedProfiles Green16

def score (t : Triple ℕ) := t.1+2*t.2.1+3*t.2.2
def values (S : Finset ℕ) := (cube S).image score
def keep (t : Triple ℕ) : Prop := t.1≠t.2.1 ∨ t.1≤t.2.2
def upperPairs (S : Finset ℕ) := (S×ˢS).filter fun p => p.1<p.2

open scoped Classical
noncomputable section

theorem twice_upper (S : Finset ℕ) : 2*(upperPairs S).card=S.card*(S.card-1) := by
  let U := upperPairs S
  have eq : S.offDiag=U ∪ U.image Prod.swap := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,b,ne⟩ := mem_offDiag.mp hp
      rcases lt_or_gt_of_ne ne with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,h⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,h⟩,rfl⟩)
    · intro hp
      rcases mem_union.mp hp with h|h
      · obtain ⟨m,lt⟩ := mem_filter.mp h
        exact mem_offDiag.mpr ⟨(mem_product.mp m).1,(mem_product.mp m).2,lt.ne⟩
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        obtain ⟨m,lt⟩ := mem_filter.mp hq
        exact mem_offDiag.mpr ⟨(mem_product.mp m).2,(mem_product.mp m).1,lt.ne'⟩
  have dis : Disjoint U (U.image Prod.swap) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨q,mq,rfl⟩ := mem_image.mp hq
    have h : q.2<q.1 := (mem_filter.mp hp).2
    have l : q.1<q.2 := (mem_filter.mp mq).2
    omega
  have back := congrArg card eq
  rw [offDiag_card,card_union_of_disjoint dis,card_image_of_injective _ Prod.swap_injective] at back
  change 2*U.card=_
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem missing (S : Finset ℕ) :
    ((cube S).filter (fun t => ¬keep t)).card=(upperPairs S).card := by
  let f := fun p : ℕ × ℕ => (p.2,p.2,p.1)
  have eq : (cube S).filter (fun t => ¬keep t)=(upperPairs S).image f := by
    ext t
    constructor
    · intro h
      obtain ⟨m,neg⟩ := mem_filter.mp h
      have r : t.1=t.2.1 ∧ t.2.2<t.1 := by simpa [keep] using neg
      obtain ⟨l,a,b⟩ := (show t.1∈S ∧ t.2.1∈S ∧ t.2.2∈S by simpa [cube] using m)
      refine mem_image.mpr ⟨(t.2.2,t.1),mem_filter.mpr ⟨mem_product.mpr ⟨b,l⟩,r.2⟩,?_⟩
      rcases t with ⟨x,y,z⟩; simp_all [f]
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨m,lt⟩ := mem_filter.mp hp
      obtain ⟨a,b⟩ := mem_product.mp m
      simp [f,cube,a,b,keep,lt]
  have inj : Function.Injective f := by
    intro p q h
    exact Prod.ext (congrArg (fun t : Triple ℕ => t.2.2) h) (congrArg Prod.fst h)
  rw [eq,card_image_of_injective _ inj]

theorem reduced (S : Finset ℕ) (free : ZhaoSolutionFree S) :
    (values S).card=((cube S).filter keep).card := by
  let R := (cube S).filter keep
  have eq : values S=R.image score := by
    apply le_antisymm _ (image_subset_image (filter_subset _ _))
    intro n hn
    obtain ⟨⟨x,y,z⟩,m,rfl⟩ := mem_image.mp hn
    by_cases k : keep (x,y,z)
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨m,k⟩)
    · have neg : x=y ∧ z<x := by simpa [keep] using k
      obtain ⟨rfl,lt⟩ := neg
      obtain ⟨a,_,b⟩ := (show x∈S ∧ x∈S ∧ z∈S by simpa [cube] using m)
      exact mem_image.mpr ⟨(z,z,x),by simp [cube,keep,a,b,lt.le],by dsimp [score]; omega⟩
  have inj : Set.InjOn score (R : Set (Triple ℕ)) := by
    rintro ⟨x,y,z⟩ hx ⟨u,v,w⟩ hu e
    obtain ⟨m,k⟩ := mem_filter.mp hx
    obtain ⟨l,j⟩ := mem_filter.mp hu
    obtain ⟨a,b,c⟩ := (show x∈S ∧ y∈S ∧ z∈S by simpa [cube] using m)
    obtain ⟨d,f,g⟩ := (show u∈S ∧ v∈S ∧ w∈S by simpa [cube] using l)
    rcases (classification ..).mp (free x a y b z c u d v f w g e) with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · rfl
    · have X : x≤u := by simpa [keep] using k
      have U : u≤x := by simpa [keep] using j
      simp [le_antisymm X U]
  rw [eq,card_image_of_injOn inj]

theorem exact_count (S : Finset ℕ) (free : ZhaoSolutionFree S) :
    2*(values S).card+S.card*(S.card-1)=2*S.card^3 := by
  have h := card_filter_add_card_filter_not (s := cube S) keep
  rw [←reduced S free,missing,cube_size] at h
  have h2 := twice_upper S
  omega

end
end Green16ZhaoDistinctTotals

#print axioms Green16ZhaoDistinctTotals.exact_count
