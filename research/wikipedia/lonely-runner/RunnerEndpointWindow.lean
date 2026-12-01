import RunnerAtomCount
import RunnerDistinctBox

/-! Exact atoms and shrinking neighborhoods for distinct positive integer speeds. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset Filter Topology

noncomputable def upperWindow (k N H : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (box k N).filter (fun v => 1/2-1/(H:ℝ)<deltaTuple (fun i => (v i:ℤ)))

theorem window_split {k N H : ℕ} (hk : 0<k) (hH : 0<H) :
    upperWindow k N H=hits k N ∪ nearMisses k N H := by
  classical
  ext v
  simp only [upperWindow,hits,nearMisses,mem_filter,mem_union]
  have hle := delta_le_half hk (fun i => (v i:ℤ))
  have hh : (0:ℝ)<1/(H:ℝ) := by positivity
  constructor
  · rintro ⟨hb,hc⟩
    exact hle.eq_or_lt.elim (fun he => Or.inl ⟨hb,he⟩) (fun hl => Or.inr ⟨hb,hc,hl⟩)
  · rintro (⟨hb,he⟩|⟨hb,hc,_⟩)
    · exact ⟨hb,by rw [he]; linarith⟩
    · exact ⟨hb,hc⟩

theorem window_error {k N H : ℕ} (hk : 1≤k) (hH : 3≤H) :
    |((2:ℝ)^(k+1)-1)*(distinctPart (upperWindow (k+1) N H)).card-(N:ℝ)^(k+1)| ≤
      2*(2:ℝ)^(k+1)*(k+1)*(N:ℝ)^k +
      ((2:ℝ)^(k+1)-1)*(((k+1:ℕ):ℝ)^2*(N:ℝ)^k+
        (k+1)*(N:ℝ)*(2*N+1)*(24*(N:ℝ))^k/(H:ℝ)^k) := by
  classical
  let A := hits (k+1) N
  let T := distinctPart (upperWindow (k+1) N H)
  let D := nearMisses (k+1) N H
  let c := (2:ℝ)^(k+1)-1
  have hc : 0≤c := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have ha : A⊆upperWindow (k+1) N H := by
    rw [window_split (by omega) (by omega)]
    exact subset_union_left
  have hab : A⊆box (k+1) N := filter_subset _ _
  have loss := distinct_loss hab
  have hmono : distinctPart A⊆T := by
    exact filter_subset_filter _ ha
  have lo : A.card≤T.card+(k+1)^2*N^k :=
    loss.trans (Nat.add_le_add_right (card_le_card hmono) _)
  have hi : T.card≤A.card+D.card := calc
    _ ≤ (upperWindow (k+1) N H).card := card_le_card (filter_subset _ _)
    _ = (A ∪ D).card := by rw [window_split (by omega) (by omega)]
    _ ≤ _ := card_union_le ..
  have hd := near_miss_count (k:=k) (N:=N) hH
  have hd' : (D.card:ℝ)≤(k+1)*(N:ℝ)*(2*N+1)*(24*(N:ℝ))^k/(H:ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast hd
  have hlo : (A.card:ℝ)≤T.card+((k+1:ℕ):ℝ)^2*(N:ℝ)^k := by exact_mod_cast lo
  have hhi : (T.card:ℝ)≤A.card+D.card := by exact_mod_cast hi
  have herr := hit_card_error (k:=k+1) (by omega) N
  simp only [Nat.add_sub_cancel] at herr
  change |c*A.card-(N:ℝ)^(k+1)| ≤ _ at herr
  have hdiff : |(T.card:ℝ)-A.card|≤((k+1:ℕ):ℝ)^2*(N:ℝ)^k+
      (k+1)*(N:ℝ)*(2*N+1)*(24*(N:ℝ))^k/(H:ℝ)^k := by
    rw [abs_le]
    constructor
    · have hd0 := (Nat.cast_nonneg D.card : 0≤(D.card:ℝ)).trans hd'
      linarith
    · have hz : 0≤((k+1:ℕ):ℝ)^2*(N:ℝ)^k := by positivity
      linarith
  change |c*T.card-(N:ℝ)^(k+1)| ≤ _
  rw [show c*T.card-(N:ℝ)^(k+1)=(c*A.card-(N:ℝ)^(k+1))+c*(T.card-A.card) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · simpa only [Nat.cast_add,Nat.cast_one] using herr
  · rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hdiff hc

#print axioms LonelyRunnerConjecture.HalfScale.window_split
#print axioms LonelyRunnerConjecture.HalfScale.window_error

end LonelyRunnerConjecture.HalfScale
