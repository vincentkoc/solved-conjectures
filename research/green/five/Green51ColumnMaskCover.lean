import Green51ColumnMaskRows

/-! # Two zero-sum sets from disjoint omitted masks -/

namespace Green51BooleanTable
open Finset
def axes : Finset V := univ.image unit
def model (R:Finset ℕ) := axes ∪ R.image extra
def cutSites (R:Finset ℕ) (a:ℕ) : Finset V :=
  (side R a).image extra ∪ (univ.filter (fun i => residue R a i=1)).image unit

theorem unit_inj : Function.Injective unit := by decide +kernel
theorem extra_inj : Function.Injective (fun j:Fin 16 => extra j.val) := by decide +kernel
theorem separate : ∀ (j:Fin 16) (i:Fin 5),extra j.val ≠ unit i := by decide +kernel
theorem normal_values : ∀ v:V,v=0 ∨ (∃ i,v=unit i) ∨ (∃ i j,i≠j ∧ v=unit i+unit j) ∨
    ∃ j:Fin 16,v=extra j.val := by decide +kernel

theorem expand_unit (u:V) : (∑ i∈univ.filter (fun i => u i=1),unit i)=u := by
  revert u;decide +kernel

theorem extra_on {R:Finset ℕ} (sub:R⊆range 16) : Set.InjOn extra (R:Set ℕ) := by
  intro i hi j hj eq
  exact congrArg Fin.val (extra_inj (a₁:=⟨i,mem_range.mp (sub hi)⟩) (a₂:=⟨j,mem_range.mp (sub hj)⟩) eq)

theorem cut_sum {R:Finset ℕ} (sub:R⊆range 16) (a:ℕ) : ∑ z∈cutSites R a,z=0 := by
  classical
  have small : side R a⊆range 16 := (filter_subset _ _).trans sub
  have sep : Disjoint ((side R a).image extra) ((univ.filter (fun i => residue R a i=1)).image unit) := by
    apply disjoint_left.mpr
    rintro _ h h'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,eq⟩ := mem_image.mp h'
    exact separate ⟨_,mem_range.mp (small hj)⟩ i eq.symm
  unfold cutSites
  rw [sum_union sep,sum_image (extra_on small),sum_image (g:=unit) (fun _ _ _ _ e => unit_inj e),expand_unit]
  exact ZModModule.add_self _

theorem covers {R:Finset ℕ} {a b:ℕ} (disj:a &&& b=0)
    (hit:∀ i:Fin 5,residue R a i=1 ∨ residue R b i=1) :
    cutSites R a∪cutSites R b=model R := by
  classical
  have inc (c) : cutSites R c⊆model R := by
    intro z hz
    rcases mem_union.mp hz with e|e
    · exact mem_union_right _ (image_subset_image (filter_subset _ _) e)
    · exact mem_union_left _ (image_subset_image (filter_subset _ _) e)
  apply Subset.antisymm (union_subset (inc a) (inc b))
  intro z hz
  rcases mem_union.mp hz with e|e
  · obtain ⟨i,_,rfl⟩ := mem_image.mp e
    rcases hit i with l|r
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,l⟩,rfl⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,r⟩,rfl⟩))
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    have eq := congrArg (fun x:ℕ => x.testBit j) disj
    change (a &&& b).testBit j=(0:ℕ).testBit j at eq
    simp only [Nat.testBit_and,Nat.zero_testBit] at eq
    by_cases l:a.testBit j=false
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,l⟩,rfl⟩))
    · have r : b.testBit j=false := by cases ha:a.testBit j <;> cases hb:b.testBit j <;> simp_all
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,r⟩,rfl⟩))
end Green51BooleanTable

#print axioms Green51BooleanTable.axes
#print axioms Green51BooleanTable.model
#print axioms Green51BooleanTable.cutSites
#print axioms Green51BooleanTable.unit_inj
#print axioms Green51BooleanTable.extra_inj
#print axioms Green51BooleanTable.separate
#print axioms Green51BooleanTable.normal_values
#print axioms Green51BooleanTable.expand_unit
#print axioms Green51BooleanTable.extra_on
#print axioms Green51BooleanTable.cut_sum
#print axioms Green51BooleanTable.covers
