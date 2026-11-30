import Green51MixedMatchingBudget
import Green51SixStarTrials

/-! # Independent finite matching trials and their shared output budget -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51MatchingParityExtremum Green51PrivateMatchingMixing Green51PartialMatchings
open scoped BigOperators symmDiff
namespace Green51SharedMarkStability

variable {ι β Ω : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [Fintype Ω] [Nonempty Ω]

def trialProb (Q : ι → Edge → Finset β) (V : ι → Ω → Finset Edge) (z : β) : ℚ :=
  𝔼 x : ι → Ω, if z∈out Q (fun i => V i (x i)) then 1 else 0

theorem trial_product (Q : ι → Edge → Finset β) (V : ι → Ω → Finset Edge) (z : β) :
    1-2*trialProb Q V z = ∏ b,𝔼 j : Ω,sign (bits (Q b) (V b j)) z := by
  have point (x : ι → Ω) : 1-2*(if z∈out Q (fun b => V b (x b)) then (1:ℚ) else 0) =
      ∏ b,sign (bits (Q b) (V b (x b))) z := by
    rw [←packed_sign]
    unfold sign
    split <;> norm_num
  rw [←product_average]
  simp_rw [←point]
  rw [expect_sub_distrib,←mul_expect,Fintype.expect_const]
  rfl

theorem trial_budget (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (V : ι → Ω → Finset Edge) (ok : ∀ b j,IsMatching (V b j)) :
    (∑ b,𝔼 j : Ω,(((V b j).card:ℚ)-((bits (fun e => Q b e ∩ exclusive Z Q b) (V b j)).card:ℚ))) ≤
      ∑ z∈shared Z Q,trialProb Q V z := by
  classical
  let L (b : ι) (e : Edge) := Q b e ∩ exclusive Z Q b
  let f (b : ι) (j : Ω) : ℚ := ((V b j).card:ℚ)-((bits (L b) (V b j)).card:ℚ)
  have point (x : ι → Ω) : ∑ b,f b (x b) ≤
      ∑ z∈shared Z Q, if z∈out Q (fun b => V b (x b)) then (1:ℚ) else 0 := by
    let M (b : ι) := V b (x b)
    have a := grow _ (pack_matching M (fun b => ok b (x b)))
    have h := a.trans (shared_output_budget Z Q sub M)
    rw [card_pack] at h
    have bound : (∑ b,((M b).card:ℚ)) ≤ (((shared Z Q) ∩ out Q M).card:ℚ)+
        ∑ b,((bits (L b) (M b)).card:ℚ) := by exact_mod_cast h
    change (∑ b,(((M b).card:ℚ)-((bits (L b) (M b)).card:ℚ))) ≤ _
    rw [sum_sub_distrib,sum_boole,filter_mem_eq_inter]
    exact sub_le_iff_le_add.mpr bound
  have avg := expect_le_expect (s:=univ) (fun x _ => point x)
  rw [expect_sum_comm,expect_sum_comm] at avg
  simp_rw [coordinate_average] at avg
  exact avg

theorem sees_bit (Q : Edge → Finset β) (z : β) (M : Finset Edge) :
    sees (edgeMarks Q z) M = decide (z∈bits Q M) := by
  classical
  induction M using Finset.induction with
  | empty => simp [sees,bits]
  | insert e M h ih =>
    rw [show bits Q (insert e M)=Q e ∆ bits Q M from fold_insert h]
    by_cases hit : z∈Q e
    · have em : e∈edgeMarks Q z := by simpa [edgeMarks] using hit
      have eq : (insert e M)∩edgeMarks Q z = insert e (M∩edgeMarks Q z) := by
        ext x
        by_cases xe : x=e <;> simp_all [xe]
      simp only [sees,eq,card_insert_of_notMem (fun m => h (mem_inter.mp m).1)]
      simp only [sees] at ih
      by_cases prev : z∈bits Q M <;> simp [prev,hit,mem_symmDiff] at ih ⊢ <;> omega
    · have no : e∉edgeMarks Q z := by simpa [edgeMarks] using hit
      have eq : (insert e M)∩edgeMarks Q z = M∩edgeMarks Q z := by
        ext x
        by_cases xe : x=e <;> simp_all [xe]
      simpa [sees,eq,hit,mem_symmDiff] using ih

theorem mean_sees (H : Finset Edge) (V : Fin 6 → Finset Edge) :
    (𝔼 k : Fin 6, if sees H (V k) then (1:ℚ) else 0) =
      ((univ.filter (fun k : Fin 6 => sees H (V k)=true)).card:ℚ)/6 := by
  rw [Fintype.expect_eq_sum_div_card,sum_boole]
  rfl

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.trial_product
#print axioms Green51SharedMarkStability.trial_budget
#print axioms Green51SharedMarkStability.sees_bit
#print axioms Green51SharedMarkStability.mean_sees
