import Erdos722PartialDesignSelfEnvelope

/-! A single bound for the fraction of all labels admitting any nonidentity block match. -/
namespace Erdos722.HigherRegularPacking
open Finset Equiv CyclicPacking RegularPacking BlockRefinements
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def failingLabels (D : Finset (Finset G)) : Finset (Perm G) :=
  univ.filter fun e => ∃ g : G,g≠1 ∧ ∃ A∈D,∃ B∈D,translateMatch A B (Equiv.mulRight g) e

def failureEnvelope (v r k : ℕ) : ℝ :=
  (∑ j∈range r,(v:ℝ)*pairEnvelope v r k j)+(v:ℝ)*selfEnvelope v r k

theorem failing_label_fraction {r k : ℕ} (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (two : 2≤k) (rk : r≤k) (room : 2*k≤Fintype.card G) :
    ((failingLabels D).card:ℝ)/(Fintype.card G).factorial≤failureEnvelope (Fintype.card G) r k := by
  let v := Fintype.card G
  let off := fun g : G => (range r).biUnion (rankMatchLabels D (Equiv.mulRight g))
  let diag := fun g : G => D.biUnion (blockHit (fixedBlocks g k))
  let M := (univ : Finset G).erase 1
  have cover : failingLabels D⊆M.biUnion (fun g => off g∪diag g) := by
    intro e he
    obtain ⟨g,ng,A,a,B,b,hit⟩ := (mem_filter.mp he).2
    apply mem_biUnion.mpr
    refine ⟨g,mem_erase.mpr ⟨ng,mem_univ _⟩,?_⟩
    by_cases eq : A=B
    · subst B
      have fix : A.map e.toEmbedding∈fixedBlocks g k := mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,uniform A a]⟩,hit⟩
      have ha : e∈blockHit (fixedBlocks g k) A := mem_filter.mpr ⟨mem_univ _,fix⟩
      exact mem_union_right (off g) (show e∈diag g from mem_biUnion.mpr ⟨A,a,ha⟩)
    · apply mem_union_left _ (mem_biUnion.mpr ⟨(B∩A).card,mem_range.mpr (thin B b A a (Ne.symm eq)),?_⟩)
      exact mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,rfl⟩,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
  let C := (∑ j∈range r,pairEnvelope v r k j)+selfEnvelope v r k
  have cost (g : G) (mg : g∈M) : ((off g∪diag g).card:ℝ)≤v.factorial*C := by
    have ne := (mem_erase.mp mg).1
    have free (x : G) : x*g≠x := fun h => ne (mul_eq_left.mp h)
    have lower : ((off g).card:ℝ) ≤ ∑ j∈range r,(v.factorial:ℝ)*pairEnvelope v r k j := by
      apply (Nat.cast_le.mpr (card_biUnion_le : (off g).card≤_)).trans
      rw [Nat.cast_sum]
      exact sum_le_sum fun j hj => rank_match_envelope D _ free uniform thin two (mem_range.mp hj).le rk room
    rw [←mul_sum] at lower
    exact (show ((off g∪diag g).card:ℝ)≤(off g).card+(diag g).card by exact_mod_cast card_union_le ..).trans
      ((add_le_add lower (self_match_envelope D g ne uniform thin rk room)).trans_eq (mul_add ..).symm)
  have non : 0≤C := by dsimp [C,pairEnvelope,selfEnvelope];positivity
  have Fp : (0:ℝ)<v.factorial := by positivity
  have mv : (M.card:ℝ)≤v := by exact_mod_cast card_le_univ M
  apply (div_le_iff₀ Fp).mpr
  calc
    _≤((M.biUnion (fun g => off g∪diag g)).card:ℝ) := by exact_mod_cast card_le_card cover
    _≤M.card*(v.factorial*C) := real_biUnion_card M _ _ cost
    _≤(v:ℝ)*(v.factorial*C) := mul_le_mul_of_nonneg_right mv (mul_nonneg Fp.le non)
    _=_ := by simp only [C,failureEnvelope,←mul_sum];ring

#print axioms failing_label_fraction
end
end Erdos722.HigherRegularPacking
