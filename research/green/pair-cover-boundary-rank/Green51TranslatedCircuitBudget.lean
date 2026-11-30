import Green51ShiftedSupportMean

/-! # Averaging the circuit inequality over translates of a row family -/

open scoped Pointwise

open Finset Green51CircuitMatching Green51SixBlocks
open scoped BigOperators symmDiff Classical
namespace Green51BoundaryRank

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq I]

theorem translated_budget (S : I → Finset V) (A : I → Finset E) (T B : Finset I)
    (contract : ∀ X,(bits S X).card≤ X.card+(bits A X).card) :
    (T.biUnion S).card+2*(bits S B\T.biUnion S).card ≤
      2*B.card+T.card+(T.biUnion A).card+2*(bits A B\T.biUnion A).card := by
  have one (U : Finset I) :
      (bits S B ∆ bits S U).card≤ B.card+U.card+(bits A B ∆ bits A U).card := by
    have h := contract (B ∆ U)
    rw [bits_delta,bits_delta] at h
    have pay := (card_le_card (show B ∆ U⊆B∪U from symmDiff_subset_union)).trans (card_union_le B U)
    omega
  have total := Nat.mul_le_mul_left 2 (sum_le_sum (s:=T.powerset) (fun U _ => one U))
  have sing := mean_support (fun i : I => {i}) T
  have same : T.biUnion (fun i => {i})=T := by ext i;simp
  simp only [bits_singleton,same] at sing
  simp only [sum_add_distrib,Nat.mul_add] at total
  rw [shifted_mean,sing,shifted_mean] at total
  simp only [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_id] at total
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^T.card)
  calc _ ≤ _ := total
       _ = _ := by ring

end Green51BoundaryRank

#print axioms Green51BoundaryRank.translated_budget
