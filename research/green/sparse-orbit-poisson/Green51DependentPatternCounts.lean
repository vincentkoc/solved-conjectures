import Green51DistinguishedTupleCoordinates
import Green51BinaryTuplePatterns

/-! # Counting assignments satisfying a nontrivial binary row -/

open scoped Pointwise

open Finset
open scoped Classical

namespace Green51SparseOrbitCounts

variable {ι V : Type*} [Fintype ι] [AddCommGroup V]

noncomputable def constrained (D : Finset V) (S : Finset ι) : Finset (ι → V) :=
  (Fintype.piFinset (fun _ : ι => D)).filter (fun x => ∑ k∈S,x k∈D)

theorem constrained_mem (D : Finset V) (S : Finset ι) (x : ι → V) :
    x∈constrained D S ↔ (∀ k,x k∈D) ∧ (∑ k∈S,x k)∈D := by
  classical
  simp only [constrained,mem_filter,Fintype.mem_piFinset]

theorem constrained_bound (D : Finset V) (S : Finset ι) (two : 2≤S.card) {ε : ℝ}
    (bound : ∀ a, ((pairRows D a).card:ℝ)≤(D.card:ℝ)^2*ε) :
    ((constrained D S).card:ℝ)≤(D.card:ℝ)^(Fintype.card ι)*ε := by
  classical
  obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp two
  let E := Fintype.piFinset (fun _ : remaining i j => D)
  let B := pairExtensions E D (outsideSum S i j)
  have maps (x : ι → V) (hx : x∈constrained D S) : splitKeys i j x∈B := by
    obtain ⟨dom,pass⟩ := mem_filter.mp hx
    have range : ∀ k,x k∈D := Fintype.mem_piFinset.mp dom
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,mem_product.mpr ⟨range i,range j⟩⟩,?_⟩
    · exact Fintype.mem_piFinset.mpr (fun k => range k.1)
    · change x i+x j+outsideSum S i j (splitKeys i j x).1∈D
      rwa [sum_split S hi hj ne]
  have count : (constrained D S).card≤B.card := by
    rw [←card_image_of_injective (constrained D S) (split_injective i j)]
    exact card_le_card (image_subset_iff.mpr maps)
  have size : E.card=D.card^(remaining i j).card := by simp [E,Fintype.card_piFinset]
  calc
    _ ≤ (B.card:ℝ) := by exact_mod_cast count
    _ = ∑ g∈E,((pairRows D (outsideSum S i j g)).card:ℝ) := by
      exact_mod_cast pair_fibres E D (outsideSum S i j)
    _ ≤ ∑ _∈E,(D.card:ℝ)^2*ε := sum_le_sum (fun g _ => bound _)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,size,Nat.cast_pow,←remaining_card ne,pow_add,mul_assoc]

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.constrained
#print axioms Green51SparseOrbitCounts.constrained_mem
#print axioms Green51SparseOrbitCounts.constrained_bound
