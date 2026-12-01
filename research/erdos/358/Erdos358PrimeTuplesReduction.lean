import Erdos358PrimeIntervalIndices
import Erdos358SimultaneousWheelPrimes

/-! The qualitative prime-tuples conjecture implies Moser's unbounded-limsup question
for sums of consecutive primes, Erdős 358. -/

open Finset Filter

namespace Erdos358Wheel

/-- Arbitrarily large common sums have a block of each length 2,4,...,2k. -/
theorem common_even_lengths (hD : PrimeTuples) (k : ℕ) (hk : 0 < k) (B : ℕ) :
    ∃ N > B, ∀ i : Fin k, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (Icc a b).card = 2*(i.val+1) ∧ ∑ j ∈ Icc a b, Nat.nth Nat.Prime j = N := by
  let W := wheel k
  have hW : 1 < W := wheel_gt_one hk
  obtain ⟨n,hn,hnB⟩ := Set.infinite_iff_exists_gt.mp (prime_rows hD hk) B
  let t := n + base W k
  let N := W*W*t
  have hnN : t ≤ N := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  refine ⟨N,lt_of_lt_of_le hnB ((Nat.le_add_right _ _).trans hnN),?_⟩
  intro i
  let C := slope W i*t
  have hC : t ≤ C := Nat.le_mul_of_pos_left _ (slope_pos i.isLt)
  have ho := (offset_strictMono (show 0 < W by omega)).monotone i.isLt.le
  have hgap : W+offset W i < C := by
    have hbase : W + offset W k + 1 ≤ t := Nat.le_add_left _ _
    omega
  have hdiv : W ∣ C := (dvd_mul_right W (W/(2*(i.val+1)))).trans (dvd_mul_right _ t)
  have pr (q : Fin (i.val+1) × Bool) : (point W C q).Prime := by
    let j : Fin k := ⟨q.1.val,lt_of_le_of_lt (Nat.le_of_lt_succ q.1.isLt) i.isLt⟩
    have h := hn i j q.2
    have hl := offset_le_base i.isLt j.isLt.le
    change offset W j ≤ slope W i*base W k at hl
    have rel : C = slope W i*n + slope W i*base W k := Nat.mul_add _ _ _
    rcases q with ⟨q,b⟩
    cases b
    · change (C-offset W q).Prime
      change (slope W i*n+(slope W i*base W k-offset W q)).Prime at h
      change offset W q ≤ _ at hl
      rwa [rel,Nat.add_sub_assoc hl]
    · change (C+offset W q).Prime
      change (slope W i*n+(slope W i*base W k+offset W q)).Prime at h
      rwa [rel,Nat.add_assoc]
  have prof := primeInterval_profile hW hdiv hgap pr
  let last : Fin (i.val+1) := ⟨i.val,by omega⟩
  have pl : (C-offset W i).Prime := pr (last,false)
  have pu : (C+offset W i).Prime := pr (last,true)
  obtain ⟨a,b,ha,hb,hlen,hs⟩ := prime_indices pl pu (by omega) (by omega)
  refine ⟨a,b,ha,hb,hlen.trans prof.1,hs.trans (prof.2.trans ?_)⟩
  change 2*(i.val+1)*(slope (wheel k) i*t) = wheel k*wheel k*t
  rw [← Nat.mul_assoc,slope_identity i.isLt]

/-- Direct implication between the types of two pinned open declarations. -/
theorem prime_set_of_prime_tuples :
    (type_of% @PrimeTuplesConjecture.prime_tuples_conjecture) →
      (type_of% @Erdos358.erdos_358.variants.prime_set) := by
  intro hD
  apply ENat.eq_top_iff_forall_ge.mpr
  intro k
  refine le_limsup_of_frequently_le ?_ ⟨⊤,Eventually.of_forall fun _ => le_top⟩
  apply frequently_atTop.mpr
  intro B
  obtain ⟨N,hN,hh⟩ := common_even_lengths hD (k+1) (by omega) B
  have hcount := count_lengths (show 0 < N by omega) hh
  exact ⟨N,hN.le,by exact_mod_cast (show k ≤ Erdos358.f (Nat.nth Nat.Prime) N by omega)⟩

end Erdos358Wheel

#print axioms Erdos358Wheel.common_even_lengths
#print axioms Erdos358Wheel.prime_set_of_prime_tuples
