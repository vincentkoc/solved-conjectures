import Green53DistanceBinIndices

/-! # A square-root-scale count for any list of Hamming readings -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

/-- Reciprocal fraction paid by a box of width `w` in each of `m` readings. -/
def small_box_cost (m T w : ℕ) := 2^(2^m)*(4*(2*T/w+1)^m)

theorem paired_balance (c : Fin m → J → F) (T w : ℕ) (tpos : 0<T) (wpos : 0<w)
    (large : 2*m*Fintype.card J ≤ T^2) :
    2^Fintype.card J ≤ small_box_cost m T w *
      (Green53AlignedBallPatterns.slab c (m+(w-1))).card := by
  classical
  obtain ⟨s,e,first,last⟩ := twin_chart (Green53AlignedBallPatterns.column c)
  let A := halfIndex s
  let B := remainderIndex s
  let c₁ (i : Fin m) (a : A) := a.1 i
  let c₂ (i : Fin m) (a : B) := a.1 i
  have restSize : Fintype.card B ≤ 2^m := by
    simpa [B,Fintype.card_fun,show Fintype.card F=2 by decide] using remainder_bound s
  have full : Fintype.card J = Fintype.card A+Fintype.card A+Fintype.card B := by
    simpa [splitIndex,A,B,Nat.add_assoc] using (Fintype.card_congr e).symm
  have restPos : (Green53AlignedBallPatterns.slab c₂ m).Nonempty := by
    apply card_pos.mp
    by_contra h
    have b := Green53AlignedBallPatterns.balanced_words c₂
    rw [Nat.eq_zero_of_not_pos h,mul_zero] at b
    exact (not_lt_of_ge b) (by positivity)
  obtain ⟨r,hr⟩ := restPos
  let pairs := sameCode (Green53AlignedBallPatterns.slab c₁ T) (distanceCode c₁ T w)
  let total := Green53AlignedBallPatterns.slab c (m+(w-1))
  have lands : (pairs:Set ((A → F) × (A → F))).MapsTo (twinWord e r) total := by
    intro uv mem
    obtain ⟨⟨hu,hv⟩,eq⟩ := (mem_sameCode _ _ uv).1 mem
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    have clos := code_close c₁ wpos hu hv eq i
    have rest := (mem_filter.mp hr).2 i
    change |rowScore (c i) (twinWord e r uv)|≤(m+(w-1:ℕ):ℕ)
    rw [twin_score c e first last r uv.1 uv.2 i]
    change |rowScore (c₁ i) uv.1-rowScore (c₁ i) uv.2+rowScore (c₂ i) r|≤_
    have cap := (abs_add_le (rowScore (c₁ i) uv.1-rowScore (c₁ i) uv.2) (rowScore (c₂ i) r)).trans (add_le_add clos rest)
    push_cast [Nat.cast_sub (show 1≤w from wpos)]
    linarith
  have count : pairs.card≤total.card := card_le_card_of_injOn (twinWord e r) lands (twin_injective e r).injOn
  have enough : 2*m*Fintype.card A ≤ T^2 := (Nat.mul_le_mul_left _ (show Fintype.card A ≤ Fintype.card J by omega)).trans large
  have pairCount := box_collisions c₁ T w tpos enough
  calc
    _ = 2^Fintype.card B*(2^Fintype.card A)^2 := by rw [full,pow_add,pow_add]; ring
    _ ≤ 2^(2^m) * (4*(2*T/w+1)^m*pairs.card) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) restSize) pairCount
    _ ≤ _ := by
      unfold small_box_cost
      rw [←Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ count
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.small_box_cost
#print axioms Green53AlignedGaussianWindows.paired_balance
