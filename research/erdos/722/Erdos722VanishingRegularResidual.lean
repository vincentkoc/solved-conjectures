import Erdos722RegularZeroAtom
import Erdos722InvolutionMeanApproximation
import Erdos722UniformRegularPackingLimit

/-! Higher-order self-matches and all matches between distinct source blocks vanish at the even boundary. -/
namespace Erdos722.RegularPoisson
open Finset Equiv Filter Topology RegularPacking HigherRegularPacking BlockRefinements CyclicPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

theorem high_order_diagonal {r k : ℕ} {D : Finset (Finset G)} (uniform : ∀ A∈D,A.card=k)
    (dc : D.card≤(Fintype.card G)^r) {g : G} (high : 3≤orderOf g) (room : 2*k≤Fintype.card G) :
    ((D.biUnion (blockHit (fixedBlocks g k))).card:ℝ) ≤
      (Fintype.card G).factorial*exceptionalRate (Fintype.card G) (r+k/3) k := by
  let v := Fintype.card G
  let K : ℝ := v.choose k
  let F : ℝ := v.factorial
  have count : (fixedBlocks g k).card ≤ v^(k/3) :=
    (noninvolution_fixed_bound g high room).trans (Nat.choose_le_pow ..)
  have each (A : Finset G) (a : A∈D) : ((blockHit (fixedBlocks g k) A).card:ℝ) ≤ (v:ℝ)^(k/3)/K*F := by
    rw [self_label_rate g (uniform A a)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast count) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have d : (D.card:ℝ)≤(v:ℝ)^r := by exact_mod_cast dc
  calc
    _ ≤ D.card*((v:ℝ)^(k/3)/K*F) := real_biUnion_card D _ _ each
    _ ≤ (v:ℝ)^r*((v:ℝ)^(k/3)/K*F) := mul_le_mul_of_nonneg_right d (by dsimp [K,F];positivity)
    _ = _ := by dsimp [exceptionalRate,v,K,F];rw [pow_add];ring

def residualEnvelope (v r k : ℕ) : ℝ :=
  (∑ j∈range r,(v:ℝ)*pairEnvelope v r k j)+exceptionalRate v (1+r+k/3) k

theorem residual_fraction {r k : ℕ} (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (two : 2≤k) (rk : r≤k) (room : 2*k≤Fintype.card G) :
    ((residualLabels D).card:ℝ)/(Fintype.card G).factorial ≤ residualEnvelope (Fintype.card G) r k := by
  let v := Fintype.card G
  let off := fun g : G => (range r).biUnion (rankMatchLabels D (Equiv.mulRight g))
  let diag := fun g : G => if 3≤orderOf g then D.biUnion (blockHit (fixedBlocks g k)) else ∅
  let M := (univ : Finset G).erase 1
  have cover : residualLabels D⊆M.biUnion (fun g => off g∪diag g) := by
    intro e he
    obtain ⟨g,ng,A,a,B,b,kind,hit⟩ := (mem_filter.mp he).2
    apply mem_biUnion.mpr
    refine ⟨g,mem_erase.mpr ⟨ng,mem_univ _⟩,?_⟩
    by_cases eq : A=B
    · subst B
      have high := kind.resolve_left (not_ne_iff.mpr rfl)
      have fix : A.map e.toEmbedding∈fixedBlocks g k := mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,uniform A a]⟩,hit⟩
      apply mem_union_right
      simp only [diag,if_pos high]
      exact mem_biUnion.mpr ⟨A,a,mem_filter.mpr ⟨mem_univ _,fix⟩⟩
    · apply mem_union_left _ (mem_biUnion.mpr ⟨(B∩A).card,mem_range.mpr (thin B b A a (Ne.symm eq)),?_⟩)
      exact mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,rfl⟩,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  let C := (∑ j∈range r,pairEnvelope v r k j)+exceptionalRate v (r+k/3) k
  have dc : D.card≤v^r := (Nat.le_mul_of_pos_right _ (Nat.choose_pos rk)).trans
    ((partial_block_count D uniform thin).trans (Nat.choose_le_pow ..))
  have cost (g : G) (mg : g∈M) : ((off g∪diag g).card:ℝ)≤v.factorial*C := by
    have ne := (mem_erase.mp mg).1
    have free (x : G) : x*g≠x := fun h => ne (mul_eq_left.mp h)
    have lower : ((off g).card:ℝ) ≤ ∑ j∈range r,(v.factorial:ℝ)*pairEnvelope v r k j := by
      apply (Nat.cast_le.mpr (card_biUnion_le : (off g).card≤_)).trans
      rw [Nat.cast_sum]
      exact sum_le_sum fun j hj => rank_match_envelope D _ free uniform thin two (mem_range.mp hj).le rk room
    rw [←mul_sum] at lower
    have upper : ((diag g).card:ℝ) ≤ v.factorial*exceptionalRate v (r+k/3) k := by
      by_cases high : 3≤orderOf g
      · simpa only [diag,if_pos high] using high_order_diagonal uniform dc high room
      · simp only [diag,if_neg high,card_empty,Nat.cast_zero]
        dsimp [exceptionalRate];positivity
    exact (show ((off g∪diag g).card:ℝ)≤(off g).card+(diag g).card by exact_mod_cast card_union_le ..).trans
      ((add_le_add lower upper).trans_eq (mul_add ..).symm)
  have non : 0≤C := by dsimp [C,pairEnvelope,exceptionalRate];positivity
  have Fp : (0:ℝ)<v.factorial := by positivity
  have mv : (M.card:ℝ)≤v := by exact_mod_cast card_le_univ M
  apply (div_le_iff₀ Fp).mpr
  calc
    _ ≤ ((M.biUnion (fun g => off g∪diag g)).card:ℝ) := by exact_mod_cast card_le_card cover
    _ ≤ M.card*(v.factorial*C) := real_biUnion_card M _ _ cost
    _ ≤ (v:ℝ)*(v.factorial*C) := mul_le_mul_of_nonneg_right mv (mul_nonneg Fp.le non)
    _ = _ := by simp only [C,residualEnvelope,exceptionalRate,←mul_sum,pow_add,pow_one];ring

theorem residual_vanish {r : ℕ} (rank : 2≤r) :
    Tendsto (fun v => residualEnvelope v r (2*r+2)) atTop (𝓝 0) := by
  have main := failure_envelope_limit rank (by omega : 2*r<2*r+2)
  have onlyPairs := main.sub (even_boundary_limit r)
  have pairs : Tendsto (fun v : ℕ => ∑ j∈range r,(v:ℝ)*pairEnvelope v r (2*r+2) j) atTop (𝓝 0) := by
    simpa [failureEnvelope,boundaryCost,show 2*r+2≠2*r+1 by omega] using onlyPairs
  simpa [residualEnvelope] using pairs.add (exceptionalRate_vanish (by omega : 1+r+(2*r+2)/3<2*r+2))

#print axioms high_order_diagonal
#print axioms residual_fraction
#print axioms residual_vanish
end
end Erdos722.RegularPoisson
