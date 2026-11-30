import CunninghamJonesShortFactorMultiples
import CunninghamJonesSmoothDegreePopulation

/-! Degrees without a sufficiently large-order prime divisor are either smooth or rare multiples. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset
open scoped Classical
noncomputable section

def hasOrderDivisor (h j : ℕ) : Prop :=
  ∃ q : ℕ,q.Prime ∧ q∣j ∧ 2^h≤q ∧ 2^h≤orderOf (2:ZMod q)

theorem order_divisor_mono {h k j : ℕ} (le : h≤k) (large : hasOrderDivisor k j) : hasOrderDivisor h j := by
  obtain ⟨q,p,d,qb,ob⟩ := large
  have small := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) le
  exact ⟨q,p,d,small.trans qb,small.trans ob⟩

def lowOrderDegrees (H : ℕ→ℕ) (X : ℕ) :=
  ((range (X+1)).filter fun j => ¬hasOrderDivisor (H (Nat.log 2 j)) j)

theorem low_order_degree_cover {b h X : ℕ} (hp : 0<h) (H : ℕ→ℕ) (mon : Monotone H)
    (top : H (Nat.log 2 X)≤h) :
    ∃ S : Finset ℕ, b*S.card≤4*X*(3*h) ∧
      (lowOrderDegrees H X).card≤2^b+S.card+(exceptionalMultiples h X).card := by
  let smooth := fun j : ℕ => ∀ q : ℕ,q.Prime → q∣j → q≤2^(3*h)
  let S := (Ico 1 (X+1)).filter fun j => 2^b≤j ∧ smooth j
  refine ⟨S,smooth_degree_count S (filter_subset _ _) (fun j hj => (mem_filter.mp hj).2.1)
    (fun j hj => (mem_filter.mp hj).2.2),?_⟩
  have sub : lowOrderDegrees H X⊆(range (2^b)∪S)∪exceptionalMultiples h X := by
    intro j hj
    obtain ⟨r,no⟩ := mem_filter.mp hj
    have jx := Nat.le_of_lt_succ (mem_range.mp r)
    by_cases large : 2^b≤j
    · have jp := (Nat.two_pow_pos b).trans_le large
      by_cases sm : smooth j
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨jp,by omega⟩,large,sm⟩))
      · simp only [smooth,not_forall,exists_prop,not_le] at sm
        obtain ⟨q,prime,div,size⟩ := sm
        have qp := (Nat.le_of_dvd jp div).trans jx
        have odd : Odd q := prime.odd_of_ne_two (by
          have : 2≤(2:ℕ)^(3*h) := Nat.le_self_pow (by omega) 2
          omega)
        have short : orderOf (2:ZMod q)<2^h := by
          by_contra! long
          have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show h≤3*h by omega)
          exact no (order_divisor_mono ((mon (Nat.log_mono_right jx)).trans top)
            ⟨q,prime,div,cap.trans size.le,long⟩)
        apply mem_union_right _
        exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨qp,prime⟩,odd,size,short⟩,
          mem_filter.mpr ⟨r,jp.ne',div⟩⟩
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
  have a := (card_le_card sub).trans (card_union_le _ _)
  have c := card_union_le (range (2^b)) S
  rw [card_range] at c
  omega

#print axioms low_order_degree_cover
end
end CunninghamChain.JonesFactorCounting
