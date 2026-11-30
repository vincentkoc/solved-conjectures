import Green51CayleyNeighborhoodDeficits
import Green51GreedyPatternEmbedding

/-! # Choosing a vertex with enough new candidates at every remaining position -/

open scoped Pointwise

open Finset
namespace Green51InducedSumsetUniversality
open scoped Classical
variable {I X : Type*} [DecidableEq I] [DecidableEq X] [Fintype X]

theorem candidate_step (R : I→I→X→X→Prop) (S : Finset I) (a : I) (D : I→Finset X)
    {T T' γ η B : ℝ} (tp : 0<T) (gp : 0≤γ) (hp : 0<η)
    (inside : ∀ j∈insert a S,T≤(D j).card) (next : T'+1≤γ*T)
    (small : (S.card:ℝ)*B^2<η^2*T^2)
    (bad : ∀ j∈S,((bad_vertices (R a j) (D j) γ).card:ℝ)*(D j).card*η^2≤B^2) :
    ∃ x∈D a,∀ j∈S,T'≤(candidates R D a j x).card := by
  classical
  let Z (j : I) := bad_vertices (R a j) (D j) γ
  let F := S.biUnion Z
  have hcap (j : I) (hj : j∈S) : ((Z j).card:ℝ)≤B^2/(T*η^2) := by
    rw [le_div_iff₀ (mul_pos tp (sq_pos_of_pos hp))]
    have hj' := inside j (mem_insert_of_mem hj)
    calc _ = ((Z j).card:ℝ)*T*η^2 := by ring
         _ ≤ ((Z j).card:ℝ)*(D j).card*η^2 := by gcongr
         _ ≤ _ := bad j hj
  have bound : (F.card:ℝ)≤S.card*(B^2/(T*η^2)) := by
    calc _ ≤ ∑ j∈S,((Z j).card:ℝ) := by exact_mod_cast card_biUnion_le
         _ ≤ ∑ _j∈S,B^2/(T*η^2) := sum_le_sum hcap
         _ = _ := by simp
  have sel : (F.card:ℝ)<(D a).card := by
    apply lt_of_lt_of_le _ (inside a (mem_insert_self a S))
    apply bound.trans_lt
    rw [←mul_div_assoc,div_lt_iff₀ (mul_pos tp (sq_pos_of_pos hp))]
    linarith only [small]
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (show F.card<(D a).card by exact_mod_cast sel)
  refine ⟨x,hx,?_⟩
  intro j hj
  have fj : x∉Z j := fun entry => out (mem_biUnion.mpr ⟨j,hj,entry⟩)
  have good : γ*(D j).card≤(((D j).filter (R a j x)).card:ℝ) :=
    le_of_not_gt (fun h => fj (mem_filter.mpr ⟨mem_univ _,h⟩))
  have loss : (((D j).filter (R a j x)).card:ℝ)≤(candidates R D a j x).card+1 := by
    dsimp [candidates]
    by_cases h : x∈(D j).filter (R a j x)
    · exact_mod_cast (card_erase_add_one h).ge
    · simp [erase_eq_of_notMem h]
  linarith only [next,mul_le_mul_of_nonneg_left (inside j (mem_insert_of_mem hj)) gp,good,loss]

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.candidate_step
