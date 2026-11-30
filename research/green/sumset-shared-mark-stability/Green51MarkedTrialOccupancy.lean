import Green51MatchingTrialPlans
import Green51InefficientSharedMarks

/-! # Occupancy saved on a shared mark met by a probe -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51PartialMatchings
open Green51MatchingParityExtremum Green51PrivateMatchingMixing
open scoped BigOperators Classical
namespace Green51SharedMarkStability

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

private theorem read_sign (A : Edge → Finset β) (M : Finset Edge) (z : β) :
    sign (bits A M) z = sampleSign (marked (fun (_ : Unit) => A) () z) M := by
  change _ = sampleSign (edgeMarks A z) M
  simp [sign,sampleSign,sees_bit]

theorem prob_at_most_one (Q : ι → Edge → Finset β) (m : ι → Mode) (z : β) :
    trialProb Q (fun b => pick (m b)) z ≤ 1 := by
  calc
    _ ≤ 𝔼 _x : ι → Fin 6,(1:ℚ) := by
      apply expect_le_expect
      intro x _
      split <;> norm_num
    _ = 1 := Fintype.expect_const _

theorem prob_probe_cap (Z : Finset β) (Q : ι → Edge → Finset β) (m : ι → Mode) (z : β)
    (hs : z∈shared Z Q) (efficient : z∉inefficient Z Q) (hit : z∈out Q (fun b => probe (m b))) :
    trialProb Q (fun b => pick (m b)) z ≤ 5/6 := by
  let H (b : ι) := marked Q b z
  have yes : Special H := by
    by_contra bad
    exact efficient (mem_filter.mpr ⟨hs,bad⟩)
  have sig (b : ι) (M : Finset Edge) : sign (bits (Q b) M) z = sampleSign (H b) M :=
    read_sign (Q b) M z
  have touch := packed_sign Q (fun b => probe (m b)) z
  rw [show sign (out Q (fun b => probe (m b))) z = -1 by simp [sign,hit]] at touch
  have probeSign : (∏ b,sampleSign (H b) (probe (m b)))=-1 := by
    calc
      _ = ∏ b,sign (bits (Q b) (probe (m b))) z := prod_congr rfl (fun b _ => (sig _ _).symm)
      _ = -1 := touch.symm
  have lo := special_trial_floor H m yes probeSign
  have eq := trial_product Q (fun b => pick (m b)) z
  simp_rw [sig] at eq
  change 1-2*trialProb Q (fun b => pick (m b)) z = ∏ b,avgSign (H b) (m b) at eq
  linarith

theorem probe_card {P : Finset β} {A : Edge → Finset β} {m : Mode} (fit : Fits P A m) :
    ((probe m).card:ℚ)=goodWeight P A := by
  cases m with
  | none => simp only [probe,card_empty,Nat.cast_zero,goodWeight,if_neg fit]
  | some u =>
    have good : Good P A := ⟨fit.1,fun z hz => by obtain ⟨v,_,eq⟩ := fit.2 z hz;exact ⟨v,eq⟩⟩
    simp [probe,goodWeight,good]

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.prob_at_most_one
#print axioms Green51SharedMarkStability.prob_probe_cap
#print axioms Green51SharedMarkStability.probe_card
