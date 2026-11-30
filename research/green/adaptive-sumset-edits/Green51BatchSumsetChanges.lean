import Green51RootedMissingSums
import Green51ForbiddenNeighbourCounts

/-! # Counting new sums when many arbitrary labels are inserted at once -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51BalancedOmissions
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

def new_values {n : ℕ} (A : Finset (Cube n)) (x : Cube n) := Green51BalancedOmissions.translate x A\(A+A)

theorem new_value_count {n : ℕ} {A : Finset (Cube n)} {x : Cube n} (outside : x∉A) :
    (new_values A x).card=influence A x := by
  have eq : new_values A x=Green51BalancedOmissions.translate x (fresh_points A x) := by
    ext z
    simp only [new_values,mem_sdiff,mem_translate,fresh_points,erase_eq_of_notMem outside,mem_filter]
    rw [add_left_comm x z,ZModModule.add_self,add_zero]
  rw [eq,translate_card,influence]

theorem overlap_cap {n D : ℕ} {A : Finset (Cube n)} (cap : row_cap A D)
    {x z : Cube n} (diff : z≠x) : (new_values A x∩new_values A z).card ≤ D := by
  have incl : Green51BalancedOmissions.translate x (new_values A x∩new_values A z) ⊆ representatives A (x+z) := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp (mem_translate.mp hy)
    have ay := mem_translate.mp (mem_sdiff.mp a).1
    have byz := mem_translate.mp (mem_sdiff.mp b).1
    refine mem_filter.mpr ⟨by simpa only [add_assoc,ZModModule.add_self,add_zero] using ay,?_⟩
    simpa only [add_comm,add_left_comm,add_assoc] using byz
  have bound := card_le_card incl
  rw [translate_card] at bound
  apply bound.trans (cap _ ?_)
  intro h
  apply diff
  calc z = x+(x+z) := by rw [←add_assoc,ZModModule.add_self,zero_add]
       _ = _ := by rw [h,add_zero]

theorem gain_shape {n : ℕ} (A U : Finset (Cube n)) :
    let V := U.biUnion (new_values A)
    (A+A)∪V ⊆ (A∪U)+(A∪U) ∧ (A∪U)+(A∪U) ⊆ (A+A)∪V∪(U+U) ∧ Disjoint (A+A) V := by
  classical
  let V := U.biUnion (new_values A)
  have old : A+A ⊆ (A∪U)+(A∪U) := add_subset_add subset_union_left subset_union_left
  have fresh : V ⊆ (A∪U)+(A∪U) := by
    intro y hy
    obtain ⟨x,hx,good⟩ := mem_biUnion.mp hy
    obtain ⟨a,ha,eq⟩ := mem_image.mp (mem_sdiff.mp good).1
    exact mem_add.mpr ⟨a,mem_union_left _ ha,x,mem_union_right _ hx,eq⟩
  have mixed {a x : Cube n} (ha : a∈A) (hx : x∈U) : a+x∈(A+A)∪V := by
    by_cases h : a+x∈A+A
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨mem_image.mpr ⟨a,ha,rfl⟩,h⟩⟩)
  refine ⟨union_subset old fresh,?_,?_⟩
  · intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
    rcases mem_union.mp ha with aA|aU <;> rcases mem_union.mp hb with bA|bU
    · exact mem_union_left _ (mem_union_left _ (add_mem_add aA bA))
    · exact mem_union_left _ (mixed aA bU)
    · rw [add_comm a b];exact mem_union_left _ (mixed bA aU)
    · exact mem_union_right _ (add_mem_add aU bU)
  · apply disjoint_left.mpr
    intro y hy hv
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp h).2 hy

theorem batch_gain {n D : ℕ} (A U : Finset (Cube n)) (dis : Disjoint U A) (cap : row_cap A D) :
    (A+A).card+(∑ x∈U,influence A x) ≤ ((A∪U)+(A∪U)).card+D*U.card^2 ∧
    ((A∪U)+(A∪U)).card ≤ (A+A).card+(∑ x∈U,influence A x)+U.card^2 := by
  let V := U.biUnion (new_values A)
  obtain ⟨lower,upper,separate⟩ := gain_shape A U
  have l := card_le_card lower
  have u := (card_le_card upper).trans (card_union_le ..)
  rw [card_union_of_disjoint separate] at l u
  have val : ∀ x∈U,(new_values A x).card=influence A x :=
    fun _ hx => new_value_count (disjoint_left.mp dis hx)
  have count := card_biUnion_le (s:=U) (t:=new_values A)
  have cov := union_overlap U (new_values A)
  rw [sum_congr rfl val] at cov count
  have j (x : Cube n) (_ : x∈U) : ∑ z∈U.erase x,(new_values A x∩new_values A z).card ≤ U.card*D := by
    calc _ ≤ ∑ _z∈U.erase x,D := sum_le_sum fun z hz => overlap_cap cap (mem_erase.mp hz).1
         _ ≤ _ := by simp only [sum_const,nsmul_eq_mul];gcongr;exact card_le_card (erase_subset ..)
  have overlaps := sum_le_sum j
  simp only [sum_const,nsmul_eq_mul] at overlaps
  have e : (U+U).card ≤ U.card*U.card := card_add_le
  constructor <;> nlinarith only [l,u,cov,count,overlaps,e]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.new_values
#print axioms Green51RootedSumsetInfluence.new_value_count
#print axioms Green51RootedSumsetInfluence.overlap_cap
#print axioms Green51RootedSumsetInfluence.gain_shape
#print axioms Green51RootedSumsetInfluence.batch_gain
