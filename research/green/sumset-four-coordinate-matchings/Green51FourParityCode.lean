import Green51SixPairBitMasks
import Green51MatchingCoverageFilter

/-! # Four binary coordinates on all nonempty matchings of six vertices -/

open scoped Pointwise

set_option maxRecDepth 200000
set_option maxHeartbeats 1500000

namespace Green51MatchingParityExtremum

private theorem three_table : ∀ a∈stars,∀ b∈stars,∀ c∈stars,∀ d∈cheap,admissible a b c d=false := by
  have test : (stars.all (fun a => stars.all (fun b => stars.all (fun c => cheap.all (fun d => !(screened a b c d))))))=true := by decide +kernel
  simp only [List.all_eq_true,Bool.not_eq_true'] at test
  intro a ha b hb c hc d hd
  exact screened_false (test a ha b hb c hc d hd)

private theorem two_table : ∀ a∈stars,∀ b∈stars,∀ c∈pairs,∀ d∈pairs,admissible a b c d=false := by
  have test : (stars.all (fun a => stars.all (fun b => pairs.all (fun c => pairs.all (fun d => !(screened a b c d))))))=true := by decide +kernel
  simp only [List.all_eq_true,Bool.not_eq_true'] at test
  intro a ha b hb c hc d hd
  exact screened_false (test a ha b hb c hc d hd)

theorem three_stars_gap (a b c d : Mask) (ad : admissible a b c d=true)
    (ha : a∈stars) (hb : b∈stars) (hc : c∈stars) : 7≤(cost d).toNat := by
  by_contra! bad
  have cheapD := (cheap_masks d).2.2 (by exact bad)
  simp [three_table a ha b hb c hc d cheapD] at ad

theorem double_pair_gap (a b c d : Mask) (ad : admissible a b c d=true)
    (ha : a∈stars) (hb : b∈stars) (hc : c∈pairs) (hd : d∈pairs) : False := by
  simp [two_table a ha b hb c hc d hd] at ad

theorem sorted_four_gap (a b c d : Mask) (ad : admissible a b c d=true)
    (ab : (cost a).toNat≤(cost b).toNat) (bc : (cost b).toNat≤(cost c).toNat) (cd : (cost c).toNat≤(cost d).toNat) :
    7≤(cost a).toNat+(cost b).toNat+(cost c).toNat+(cost d).toNat := by
  by_contra! low
  have ha := (cheap_masks a).1 (by change (cost a).toNat<3;omega)
  have hb := (cheap_masks b).1 (by change (cost b).toNat<3;omega)
  by_cases hc : c∈stars
  · have z := three_stars_gap a b c d ad ha hb hc
    omega
  have cc : 3≤(cost c).toNat := by
    by_contra! h
    exact hc ((cheap_masks c).1 h)
  have ccheap := (cheap_masks c).2.1 (by change (cost c).toNat<6;omega)
  have dcheap := (cheap_masks d).2.1 (by change (cost d).toNat<6;omega)
  rcases dcheap with ds|ds
  · rw [star_scores _ ds] at cd
    change (cost c).toNat≤0 at cd
    omega
  · exact double_pair_gap a b c d ad ha hb (ccheap.resolve_left hc) ds

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.three_stars_gap
#print axioms Green51MatchingParityExtremum.double_pair_gap
#print axioms Green51MatchingParityExtremum.sorted_four_gap
