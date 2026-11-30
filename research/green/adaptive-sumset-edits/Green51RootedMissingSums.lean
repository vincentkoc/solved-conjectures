import Green51PopularLayerSwap

/-! # Single-label gains and their sensitivity on samples with bounded multiplicities -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

def fresh_points {n : ℕ} (A : Finset (Cube n)) (x : Cube n) :=
  (A.erase x).filter fun y => x+y∉(A.erase x)+(A.erase x)

def influence {n : ℕ} (A : Finset (Cube n)) (x : Cube n) := (fresh_points A x).card

def row_cap {n : ℕ} (A : Finset (Cube n)) (D : ℕ) :=
  ∀ z : Cube n, z≠0 → (representatives A z).card ≤ D

theorem fresh_bound {n : ℕ} (A : Finset (Cube n)) (x : Cube n) : influence A x ≤ A.card :=
  card_le_card ((filter_subset ..).trans (erase_subset ..))

theorem exposed_difference {n : ℕ} (A B : Finset (Cube n)) (x : Cube n) :
    fresh_points B x\fresh_points A x ⊆
      (B\A)∪((A\B).erase x).biUnion (fun z => representatives A (x+z)) := by
  intro y hy
  obtain ⟨inB,outA⟩ := mem_sdiff.mp hy
  obtain ⟨yb,miss⟩ := mem_filter.mp inB
  obtain ⟨yx,yB⟩ := mem_erase.mp yb
  by_cases yA : y∈A
  · apply mem_union_right
    have hit : x+y∈(A.erase x)+(A.erase x) := by
      by_contra bad
      exact outA (mem_filter.mpr ⟨mem_erase.mpr ⟨yx,yA⟩,bad⟩)
    obtain ⟨u,hu,v,hv,sum⟩ := mem_add.mp hit
    have charge {z t : Cube n} (hz : z∈A.erase x) (ht : t∈A.erase x) (no : z∉B) (eq : z+t=x+y) :
        y∈((A\B).erase x).biUnion (fun w => representatives A (x+w)) := by
      obtain ⟨nz,za⟩ := mem_erase.mp hz
      refine mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨nz,mem_sdiff.mpr ⟨za,no⟩⟩,mem_filter.mpr ⟨yA,?_⟩⟩
      have e : (x+z)+y=t := calc
        _ = z+(x+y) := by abel
        _ = _ := by rw [←eq,←add_assoc,ZModModule.add_self,zero_add]
      rw [e]
      exact (mem_erase.mp ht).2
    by_cases ub : u∈B
    · by_cases vb : v∈B
      · exact (miss (sum ▸ add_mem_add (mem_erase.mpr ⟨(mem_erase.mp hu).1,ub⟩)
            (mem_erase.mpr ⟨(mem_erase.mp hv).1,vb⟩))).elim
      · exact charge hv hu vb ((add_comm v u).trans sum)
    · exact charge hu hv ub sum
  · exact mem_union_left _ (mem_sdiff.mpr ⟨yB,yA⟩)

theorem directed_comparison {n D : ℕ} {A B : Finset (Cube n)} (x : Cube n) (cap : row_cap A D) :
    influence B x ≤ influence A x+(B\A).card+D*(A\B).card := by
  classical
  have area : ∀ z∈(A\B).erase x, (representatives A (x+z)).card ≤ D := by
    intro z hz
    apply cap
    intro eq
    have e : z=x := calc
      _ = x+(x+z) := by rw [←add_assoc,ZModModule.add_self,zero_add]
      _ = _ := by rw [eq,add_zero]
    exact (mem_erase.mp hz).1 e
  have c := (card_le_card (exposed_difference A B x)).trans (card_union_le ..)
  have b := (card_biUnion_le (s:=(A\B).erase x) (t:=fun z => representatives A (x+z))).trans
    (sum_le_sum area)
  simp only [sum_const,nsmul_eq_mul] at b
  have e := Nat.mul_le_mul_right D (card_le_card (erase_subset x (A\B)))
  have incl : fresh_points B x ⊆ fresh_points A x ∪ (fresh_points B x\fresh_points A x) := by
    intro y h;by_cases a : y∈fresh_points A x <;> simp [h,a]
  have h := (card_le_card incl).trans (card_union_le ..)
  unfold influence
  nlinarith only [c,b,e,h]

theorem capped_comparison {n D : ℕ} {A B : Finset (Cube n)} (x : Cube n)
    (sizes : A.card=B.card) (cap : row_cap A D) :
    influence B x ≤ influence A x+(D+1)*(B\A).card := by
  have d : (A\B).card=(B\A).card := by rw [card_sdiff,card_sdiff,sizes,inter_comm]
  have h := directed_comparison (B:=B) x cap
  rw [d] at h
  nlinarith only [h]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.fresh_points
#print axioms Green51RootedSumsetInfluence.influence
#print axioms Green51RootedSumsetInfluence.row_cap
#print axioms Green51RootedSumsetInfluence.fresh_bound
#print axioms Green51RootedSumsetInfluence.exposed_difference
#print axioms Green51RootedSumsetInfluence.directed_comparison
#print axioms Green51RootedSumsetInfluence.capped_comparison
