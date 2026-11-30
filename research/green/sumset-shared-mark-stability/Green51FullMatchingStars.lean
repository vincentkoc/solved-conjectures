import Green51EncodedMatchingBias
import Green51SixPairBitMasks

/-! # Full vertex stars are exactly the local marks of minimum cost -/

open scoped Pointwise

open Finset Green51MatchingFrequency Green51SixBlocks Green51MatchingParityExtremum Green51PartialMatchings
namespace Green51SharedMarkStability

def starAt (v : Site) : Finset Edge := univ.filter fun e => v∈endpoints e
def FullStar (H : Finset Edge) : Prop := ∃ v : Site, H=starAt v

theorem encode_injective : Function.Injective encode := by
  intro H K eq
  ext e
  have same := congrArg (fun u : Mask => u.getLsbD (edgeIndex e)) eq
  simpa only [read_encode,decide_eq_decide] using same

private theorem star_table : ∀ v : Site, encode (starAt v)∈stars := by decide +kernel
private theorem all_centres : stars.all (fun u => decide (∃ v : Site, u=encode (starAt v)))=true := by
  decide +kernel

theorem star_iff (H : Finset Edge) : FullStar H ↔ encode H∈stars := by
  constructor
  · rintro ⟨v,rfl⟩
    exact star_table v
  · intro h
    obtain ⟨v,e⟩ := of_decide_eq_true (List.all_eq_true.mp all_centres _ h)
    exact ⟨v,encode_injective e⟩

theorem strict_penalty (H : Finset Edge) (h : ¬ FullStar H) : 2/35 ≤ penalty H := by
  have floor : 3≤(cost (encode H)).toNat := by
    by_contra! low
    exact h ((star_iff H).mpr ((cheap_masks _).1 low))
  rw [encoded_penalty]
  have cast : (3:ℚ) ≤ (cost (encode H)).toNat := by exact_mod_cast floor
  linarith

theorem strict_bias (H : Finset Edge) (h : ¬FullStar H) : -3/5 ≤ bias H := by
  have bound := strict_penalty H h
  unfold penalty at bound
  linarith

theorem star_on_perfect : ∀ v : Site, ∀ b : Factor, ((matching b) ∩ starAt v).card=1 := by
  decide +kernel

end Green51SharedMarkStability

#print axioms Green51SharedMarkStability.encode_injective
#print axioms Green51SharedMarkStability.star_iff
#print axioms Green51SharedMarkStability.strict_penalty
#print axioms Green51SharedMarkStability.strict_bias
#print axioms Green51SharedMarkStability.star_on_perfect
