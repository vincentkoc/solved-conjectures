import Green51StarTrialSigns
import Green51ThreeStarBlockPlans

/-! # Expected gain and the private-free edge from three star coordinates -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingFrequency
open Green51MatchingParityExtremum Green51PrivateMatchingMixing
open scoped BigOperators Classical
namespace Green51SharedMarkStability

variable {β : Type*} [DecidableEq β]
def Fits (P : Finset β) (A : Edge → Finset β) : Mode → Prop
  | none => ¬ Good P A
  | some u => P.card=3 ∧ ∀ z∈P,∃ v∈centres u,edgeMarks A z=starAt v

theorem choose_mode (P : Finset β) (A : Edge → Finset β) : ∃ m,Fits P A m := by
  by_cases h : Good P A
  · let σ := (equivFinOfCardEq h.1).symm
    choose c hc using fun z : (↑P : Type _) => h.2 z.val z.property
    obtain ⟨u,ca,cb,cc⟩ := cover_three (c (σ 0)) (c (σ 1)) (c (σ 2))
    have inside (i : Fin 3) : c (σ i)∈centres u := by fin_cases i <;> assumption
    refine ⟨some u,h.1,?_⟩
    intro z hz
    let a : (↑P : Type _) := ⟨z,hz⟩
    exact ⟨c a,by simpa using inside (σ.symm a),hc a⟩
  · exact ⟨none,h⟩

private theorem fits_good {P : Finset β} {A : Edge → Finset β} {u : Fin 20} (h : Fits P A (some u)) : Good P A :=
  ⟨h.1,fun z hz => by obtain ⟨v,_,hv⟩ := h.2 z hz;exact ⟨v,hv⟩⟩

theorem probe_clear (P : Finset β) (A : Edge → Finset β) (sub : ∀ e,A e⊆P) {m : Mode}
    (fit : Fits P A m) : bits A (probe m)=∅ := by
  cases m with
  | none => simp [probe,bits]
  | some u =>
    have clear : A (innerEdge u 0)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨v,vc,eq⟩ := fit.2 z (sub _ hz)
      have marked : innerEdge u 0∈edgeMarks A z := mem_filter.mpr ⟨mem_univ _,hz⟩
      exact centre_clear u v vc (eq ▸ marked)
    simp [probe,bits,clear]

private theorem local_subset (P : Finset β) (A : Edge → Finset β) (sub : ∀ e,A e⊆P) (M : Finset Edge) :
    bits A M⊆P := (bits_subset A M).trans (biUnion_subset.mpr (fun e _ => sub e))

private theorem star_expected {P : Finset β} {A : Edge → Finset β} (sub : ∀ e,A e⊆P) {u : Fin 20}
    (fit : Fits P A (some u)) : (𝔼 k : Fin 6,((bits A (trial u k)).card:ℚ)) = 1/2 := by
  have as_sum (k : Fin 6) : ((bits A (trial u k)).card:ℚ) =
      ∑ z∈P, if z∈bits A (trial u k) then (1:ℚ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (local_subset P A sub _)]
  simp_rw [as_sum]
  rw [expect_sum_comm]
  have term (z : β) (hz : z∈P) : (𝔼 k : Fin 6, if z∈bits A (trial u k) then (1:ℚ) else 0) = 1/6 := by
    obtain ⟨v,vc,eq⟩ := fit.2 z hz
    have hit (k : Fin 6) : (if z∈bits A (trial u k) then (1:ℚ) else 0) =
        if sees (starAt v) (trial u k) then 1 else 0 := by
      rw [←eq,sees_bit]
      simp
    simp_rw [hit]
    rw [mean_sees]
    change (visits u v:ℚ)/6=1/6
    rw [visits_once u v vc]
    norm_num
  rw [sum_congr rfl term,sum_const,nsmul_eq_mul,fit.1]
  norm_num

theorem expected_gain (P : Finset β) (A : Edge → Finset β) (sub : ∀ e,A e⊆P) {m : Mode} (fit : Fits P A m) :
    3-(P.card:ℚ)+goodWeight P A ≤ 𝔼 k : Fin 6,(((pick m k).card:ℚ)-((bits A (pick m k)).card:ℚ)) := by
  cases m with
  | none =>
    have size : ((bits A (matching 0)).card:ℚ) ≤ (P.card:ℚ) := by exact_mod_cast card_le_card (local_subset P A sub _)
    simp only [goodWeight,if_neg fit,pick,(factors 0).1,Nat.cast_ofNat,Fintype.expect_const,add_zero]
    linarith
  | some u =>
    have avg : (𝔼 k : Fin 6,((trial u k).card:ℚ)) = 3/2 := by
      rw [Fintype.expect_eq_sum_div_card,←Nat.cast_sum,trial_mass]
      norm_num
    rw [goodWeight,if_pos (fits_good fit),fit.1,expect_sub_distrib]
    change 3-(3:ℚ)+1≤(𝔼 k : Fin 6,((trial u k).card:ℚ))-(𝔼 k : Fin 6,((bits A (trial u k)).card:ℚ))
    rw [avg,star_expected sub fit]
    norm_num

theorem picked_matching (m : Mode) (k : Fin 6) : IsMatching (pick m k) := by
  cases m with
  | none => exact (factors 0).2
  | some u => exact trial_matching u k

theorem probe_matching (m : Mode) : IsMatching (probe m) := by
  cases m with
  | none => simp [probe,IsMatching]
  | some u => simpa only [probe,first_singleton] using trial_matching u 0

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.choose_mode
#print axioms Green51SharedMarkStability.probe_clear
#print axioms Green51SharedMarkStability.expected_gain
#print axioms Green51SharedMarkStability.picked_matching
#print axioms Green51SharedMarkStability.probe_matching
