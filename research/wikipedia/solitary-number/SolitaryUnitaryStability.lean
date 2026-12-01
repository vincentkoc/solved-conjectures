import SolitaryRoundedPrefix
import SolitaryUnitaryDivisors
import SolitaryTenEquation

/-! An almost-solution of bounded prime support contains an exactly matching unitary divisor. -/
open Finset
open scoped ArithmeticFunction.sigma
namespace SolitaryNumber.ClubHeight

theorem abundancy_ratio {n : ℕ} (hn : 0 < n) :
    n.abundancyIndex*(n : ℚ)=(σ 1 n : ℚ) := by
  rw [Nat.abundancyIndex,ArithmeticFunction.sigma_one_apply,Nat.cast_sum,div_mul_cancel₀]
  exact_mod_cast hn.ne'

private theorem normalized_products {n : ℕ} (hn : 0 < n) :
    n.abundancyIndex*tailProduct n.primeFactors=tailProduct (n.primeFactors.image (powerEvent n)) := by
  have all := part_product (n := n) (U := n.primeFactors) Subset.rfl
  rw [show part n n.primeFactors=n from (Nat.prod_primeFactors_pow_factorization hn.ne').symm] at all
  apply mul_left_cancel₀ (show (n : ℚ) ≠ 0 by exact_mod_cast hn.ne')
  rw [← abundancy_ratio hn] at all
  linear_combination all

theorem near_unitary_divisor {n A B K : ℕ} (odd : Odd n) (square : IsSquare n) (hb : Odd B)
    (k : n.primeFactors.card ≤ K)
    (near : 2*(windowHeight A B K : ℚ)*|(A : ℚ)-B*n.abundancyIndex| < 1) :
    ∃ u v : ℕ, n=u*v ∧ u.Coprime v ∧ 0<u ∧ u ≤ windowHeight A B K ∧ A*u=B*σ 1 u := by
  let L := n.primeFactors
  let q := powerEvent n
  have hn : 0 < n := by obtain ⟨r,hr⟩ := odd; omega
  have base (p : ℕ) (hp : p ∈ L) : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
  have pos (v : ℕ) (hv : v ∈ L ∪ L.image q) : 0 < v := by
    rcases mem_union.mp hv with h|h
    · exact (base v h).le
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact (Nat.zero_le p).trans_lt (event_gt n p hp)
  have close : 2*(windowHeight A B K : ℚ)*|(A : ℚ)*tailProduct L-(B : ℚ)*tailProduct (L.image q)| < 1 := by
    have eq : (A : ℚ)*tailProduct L-(B : ℚ)*tailProduct (L.image q)=
        tailProduct L*((A : ℚ)-B*n.abundancyIndex) := by
      rw [← normalized_products hn]
      ring
    rw [eq,abs_mul,abs_of_nonneg (positive_tail base).le]
    have le := (tail_bounds L 1 (by decide) (fun v hv => (base v hv).le)).2.1
    have cmp := mul_le_mul_of_nonneg_right le (abs_nonneg ((A : ℚ)-B*n.abundancyIndex))
    rw [one_mul] at cmp
    exact (mul_le_mul_of_nonneg_left cmp (by positivity)).trans_lt near
  obtain ⟨S,sub,ini,lim,eq⟩ := rounded_prefix L (L.image q) A B K k (card_image_le.trans k) pos close
  let U := S ∩ L
  let V := L.filter fun p => q p ∈ S
  have ul : U ⊆ L := inter_subset_right
  have vl : V ⊆ L := filter_subset ..
  obtain ⟨vu,im,partEq⟩ := prefix_data base (event_gt n) sub ini eq
  change V ⊆ U at vu
  change S ∩ L.image q=V.image q at im
  change (A : ℚ)*tailProduct U=(B : ℚ)*tailProduct (V.image q) at partEq
  have doneAll : V=U := by
    by_contra ne
    exact unfinished_prefix_ne (ssubset_of_subset_of_ne vu ne) hb (fun p hp => odd_factors odd p (ul hp))
      (fun p hp => base p (ul hp)) (fun p hp => event_gt n p (vl hp))
      (fun _ h _ h' e => event_inj n (vl h) (vl h') e) (fun p hp => event_geometry n p (vl hp))
      (fun p hp => local_sum_odd odd square p (vl hp)) partEq
  rw [doneAll] at partEq im
  obtain ⟨v,factor,cop⟩ := unitary_part hn.ne' ul
  refine ⟨part n U,v,factor,cop,part_pos ul,?_,exact_part ul partEq⟩
  apply (part_le_prefix ul _ (fun v hv => pos v (sub hv))).trans lim
  rw [← im]
  exact inter_subset_left

#print axioms SolitaryNumber.ClubHeight.abundancy_ratio
#print axioms SolitaryNumber.ClubHeight.near_unitary_divisor
end SolitaryNumber.ClubHeight
