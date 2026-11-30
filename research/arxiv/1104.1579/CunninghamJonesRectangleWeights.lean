import CunninghamJonesGridBudget

/-! Bit weights for primes supporting a multiplicative-order relation.
The exponents of two and of the moving prime have separate cutoffs. -/
namespace CunninghamChain.JonesOrderGrid
open Finset
open scoped Classical
noncomputable section

def primeWeight (s : Finset ℕ) := ∑ p∈s, (Nat.log 2 p+1)

theorem weight_union (s t : Finset ℕ) :
    primeWeight (s ∪ t) ≤ primeWeight s + primeWeight t := by
  unfold primeWeight
  have h := sum_union_inter (s₁:=s) (s₂:=t) (f:=fun p : ℕ => Nat.log 2 p+1)
  omega

theorem weight_biUnion {α : Type*} (s : Finset α) (f : α → Finset ℕ) :
    primeWeight (s.biUnion f) ≤ ∑ a∈s,primeWeight (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primeWeight]
  | @insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (weight_union ..).trans (Nat.add_le_add_left ih _)

theorem weight_factors {v L : ℕ} (size : v≤2^L) :
    primeWeight v.primeFactors ≤ 2*L := by
  rcases Nat.eq_zero_or_pos v with rfl|pos
  · simp [primeWeight]
  exact prime_bit_sum pos size

theorem one_weight {a L : ℕ} (size : a≤2^L) (H : ℕ) :
    primeWeight (oneFactors a H) ≤ 2*L*H^2 := by
  apply (weight_biUnion ..).trans
  calc
    _ ≤ ∑ _j∈Icc 1 H, 2*(L*H) := by
      apply sum_le_sum
      intro j hj
      apply weight_factors
      calc
        _ ≤ a^j := Nat.sub_le ..
        _ ≤ (2^L)^j := Nat.pow_le_pow_left size _
        _ = 2^(L*j) := (pow_mul ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L (mem_Icc.mp hj).2)
    _ = _ := by simp [Nat.card_Icc];ring

theorem rectangle_weight {a L : ℕ} (size : a≤2^L) (R S : ℕ) :
    primeWeight (rectangleFactors 2 a R S) ≤ (R+1)*(S+1)*(4*(R+L*S)) := by
  let box := range (R+1) ×ˢ range (S+1)
  apply (weight_biUnion ..).trans
  calc
    _ ≤ ∑ _ij∈box, 4*(R+L*S) := by
      apply sum_le_sum
      rintro ⟨i,j⟩ hij
      obtain ⟨ir,js⟩ := mem_product.mp hij
      have a' : a^j ≤ 2^(L*S) := by
        calc
          _ ≤ (2^L)^j := Nat.pow_le_pow_left size _
          _ = 2^(L*j) := (pow_mul ..).symm
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L (Nat.lt_succ_iff.mp (mem_range.mp js)))
      have b' : 2^i ≤ (2:ℕ)^R := Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp ir))
      have prod : 2^i*a^j-1 ≤ 2^(R+L*S) := (Nat.sub_le ..).trans (by rw [pow_add];exact Nat.mul_le_mul b' a')
      have dist : Nat.dist (2^i) (a^j) ≤ 2^(R+L*S) := by
        have x := b'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show R ≤ R+L*S by omega))
        have y := a'.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show L*S ≤ R+L*S by omega))
        rcases le_total (2^i) (a^j) with h|h
        · simpa [Nat.dist,Nat.sub_eq_zero_of_le h] using (Nat.sub_le (a^j) (2^i)).trans y
        · simpa [Nat.dist,Nat.sub_eq_zero_of_le h] using (Nat.sub_le (2^i) (a^j)).trans x
      exact (weight_union ..).trans ((Nat.add_le_add (weight_factors prod) (weight_factors dist)).trans (by omega))
    _ = _ := by simp [box]

#print axioms rectangle_weight
#print axioms one_weight
end
end CunninghamChain.JonesOrderGrid
