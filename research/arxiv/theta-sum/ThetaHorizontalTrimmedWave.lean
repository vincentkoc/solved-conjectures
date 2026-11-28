import ThetaHorizontalRationalArcs
import ThetaHorizontalTable

/-! Removing flagged rational-angle rows from the canonical horizontal signal. -/
namespace Arxiv.«2501.03234».ThetaHorizontalTrimmedWave
open Finset ThetaHorizontalRationalArcs ThetaAdditiveReciprocity
open scoped Classical
noncomputable section

def retained (p N j Q H : ℕ) :=
  ∑ i∈(range N).filter (fun i => ¬near p j (i+1) Q H),row p i (j:ℤ)

theorem error {p N R j Q H : ℕ} (hN : N≤R) :
    ‖horizontal p N (j:ℤ)-retained p N j Q H‖≤(flagged p j R Q H).card := by
  let A := (range N).filter (fun i => near p j (i+1) Q H)
  have hc : A.card≤(flagged p j R Q H).card := by
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨hi,hs⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le i),(mem_range.mp hi).trans_le hN⟩,hs⟩
    · intro a _ b _ he
      dsimp at he
      omega
  have hs : horizontal p N (j:ℤ)-retained p N j Q H=∑ i∈A,row p i (j:ℤ) := by
    rw [horizontal,←sum_filter_add_sum_filter_not (range N) (fun i => near p j (i+1) Q H)]
    simp only [A,retained,add_sub_cancel_right]
  rw [hs]
  apply (norm_sum_le ..).trans
  simpa [row] using (show (A.card:ℝ)≤(flagged p j R Q H).card by exact_mod_cast hc)

theorem half {p N R j Q H : ℕ} (hN : N≤R) (hj : 2*((flagged p j R Q H).card:ℝ)<‖horizontal p N (j:ℤ)‖) :
    ‖horizontal p N (j:ℤ)‖/2<‖retained p N j Q H‖ := by
  have he := error (p:=p) (j:=j) (Q:=Q) (H:=H) hN
  have ht := norm_sub_norm_le (horizontal p N (j:ℤ)) (retained p N j Q H)
  linarith only [hj,he,ht]

#print axioms error
#print axioms half
end
end Arxiv.«2501.03234».ThetaHorizontalTrimmedWave
