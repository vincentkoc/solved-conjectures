import Green51FourPrivatePenalty

/-! # Counting the private marks outside the six full stars near equality -/

open scoped Pointwise

open Finset Green51SixBlocks Green51PartialMatchings
open scoped BigOperators Classical
namespace Green51MatchingParityExtremum

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
def nonstarCount (Z : Finset β) (Q : ι → Edge → Finset β) : ℕ :=
  ∑ b, ((exclusive Z Q b).filter (fun z => encode (marked Q b z)∉stars)).card

private theorem charge_nonstar (H : Finset Edge) : (if encode H∉stars then (2/35:ℚ) else 0) ≤ penalty H := by
  by_cases star : encode H∈stars
  · simpa [star] using penalty_nonneg H
  · have low : 3≤(cost (encode H)).toNat := by
      by_contra! low
      exact star ((cheap_masks (encode H)).1 low)
    have rat : (3:ℚ)≤((cost (encode H)).toNat:ℚ) := by exact_mod_cast low
    rw [if_pos star,encoded_penalty]
    linarith

theorem nonstar_stability (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) : 2*nonstarCount Z Q+1365*Fintype.card ι≤420*Z.card := by
  classical
  have one (b : ι) : 2/35*((((exclusive Z Q b).filter (fun z => encode (marked Q b z)∉stars)).card):ℚ) ≤
      privateCost Z Q b := by
    have h := sum_le_sum (s:=exclusive Z Q b) (fun z _ => charge_nonstar (marked Q b z))
    calc
      _ = ∑ z∈exclusive Z Q b, if encode (marked Q b z)∉stars then (2/35:ℚ) else 0 := by
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := h
  have sum := sum_le_sum (s:=univ) (fun b _ => one b)
  rw [←mul_sum,←Nat.cast_sum] at sum
  change 2/35*(nonstarCount Z Q:ℚ)≤_ at sum
  exact_mod_cast (show 2*(nonstarCount Z Q:ℚ)+1365*(Fintype.card ι:ℚ)≤420*(Z.card:ℚ) by
    linarith [support_balance Z Q sub grow])

theorem tight_stars (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e,Q b e⊆Z)
    (grow : Expands Q) (tight : 13*Fintype.card ι=4*Z.card) :
    ∀ b,∀ z∈exclusive Z Q b,encode (marked Q b z)∈stars := by
  have bound := nonstar_stability Z Q sub grow
  have zero : nonstarCount Z Q=0 := by omega
  intro b z hz
  by_contra bad
  have pos : 0<((exclusive Z Q b).filter (fun w => encode (marked Q b w)∉stars)).card :=
    card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,bad⟩⟩
  have le := single_le_sum (s:=(univ : Finset ι))
    (f:=fun c => ((exclusive Z Q c).filter (fun w => encode (marked Q c w)∉stars)).card)
    (fun c _ => Nat.zero_le _) (mem_univ b)
  change _ ≤ nonstarCount Z Q at le
  omega

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.nonstar_stability
#print axioms Green51MatchingParityExtremum.tight_stars
