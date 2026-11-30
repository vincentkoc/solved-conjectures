import CunninghamJonesOrderGrid

/-! Integer witnesses for small multiplicative orders, counted once for each
possible exponent or pair of exponent differences. -/
namespace CunninghamChain.JonesOrderGrid
open Finset
open scoped Classical
noncomputable section

def oneFactors (a H : ℕ) := (Icc 1 H).biUnion fun j => (a^j-1).primeFactors

def rectangleFactors (a b R S : ℕ) := (range (R+1) ×ˢ range (S+1)).biUnion fun ij =>
  (a^ij.1*b^ij.2-1).primeFactors ∪ (Nat.dist (a^ij.1) (b^ij.2)).primeFactors

def twoFactors (a b R : ℕ) := rectangleFactors a b R R

theorem one_mem {a q H : ℕ} [pr : Fact q.Prime] (ha : 1 < a)
    (nz : (a:ZMod q) ≠ 0) (small : orderOf (a:ZMod q) ≤ H) : q ∈ oneFactors a H := by
  let j := orderOf (a:ZMod q)
  have pos : 0 < j := (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1,Nat.sub_pos_of_lt pr.out.one_lt,ZMod.pow_card_sub_one_eq_one nz⟩).orderOf_pos
  have high := Nat.one_lt_pow pos.ne' ha
  have eq : ((a^j:ℕ):ZMod q)=(1:ℕ) := by simp [j]
  exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨pos,small⟩,Nat.mem_primeFactors.mpr
    ⟨pr.out,((ZMod.natCast_eq_natCast_iff ..).mp eq).symm.dvd',by omega⟩⟩

theorem rectangle_mem {a b q R S : ℕ} [pr : Fact q.Prime] (pa : a.Prime) (pb : b.Prime) (diff : a ≠ b)
    (na : (a:ZMod q) ≠ 0) (nb : (b:ZMod q) ≠ 0)
    (small : jointOrder a b q < (R+1)*(S+1)) : q ∈ rectangleFactors a b R S := by
  obtain ⟨i,hi,k,hk,pos,rel⟩ := rectangle_relation na nb small
  apply mem_biUnion.mpr
  refine ⟨(i,k),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
  change q ∈ (a^i*b^k-1).primeFactors ∪ (Nat.dist (a^i) (b^k)).primeFactors
  have high : 1 < a^i*b^k := by
    rcases pos with pos|pos
    · exact (Nat.one_lt_pow pos.ne' pa.one_lt).trans_le (Nat.le_mul_of_pos_right _ (pow_pos pb.pos k))
    · exact (Nat.one_lt_pow pos.ne' pb.one_lt).trans_le (Nat.le_mul_of_pos_left _ (pow_pos pa.pos i))
  rcases rel with plus|minus
  · apply mem_union_left
    have eq : ((a^i*b^k:ℕ):ZMod q)=((1:ℕ):ZMod q) := by simpa using plus
    exact Nat.mem_primeFactors.mpr ⟨pr.out,((ZMod.natCast_eq_natCast_iff ..).mp eq).symm.dvd',by omega⟩
  · apply mem_union_right
    have ne : a^i ≠ b^k := by
      intro h
      by_cases z : i=0
      · have kp : k ≠ 0 := by omega
        exact (Nat.one_lt_pow kp pb.one_lt).ne (by simpa [z] using h)
      · have dvd : a∣b^k := h ▸ dvd_pow_self a z
        exact diff ((Nat.prime_dvd_prime_iff_eq pa pb).mp (pa.dvd_of_dvd_pow dvd))
    have eq : a^i ≡ b^k [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using minus)
    apply Nat.mem_primeFactors.mpr
    refine ⟨pr.out,?_,fun h => ne (Nat.eq_of_dist_eq_zero h)⟩
    unfold Nat.dist
    exact dvd_add eq.symm.dvd' eq.dvd'

theorem two_mem {a b q R : ℕ} [pr : Fact q.Prime] (pa : a.Prime) (pb : b.Prime) (diff : a ≠ b)
    (na : (a:ZMod q) ≠ 0) (nb : (b:ZMod q) ≠ 0)
    (small : jointOrder a b q < (R+1)^2) : q ∈ twoFactors a b R :=
  rectangle_mem pa pb diff na nb (by simpa only [pow_two] using small)

private theorem factor_count {x k : ℕ} (h : x ≤ 2^k) : x.primeFactors.card ≤ k := by
  rcases Nat.eq_zero_or_pos x with rfl|pos
  · simp
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    (2:ℕ)^x.primeFactors.card = ∏ _p∈x.primeFactors, 2 := by simp
    _ ≤ ∏ p∈x.primeFactors, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ x := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd x)
    _ ≤ _ := h

theorem one_count (a H L : ℕ) (size : a ≤ 2^L) :
    (oneFactors a H).card ≤ H*(L*H) := by
  apply (card_biUnion_le ..).trans
  calc
    _ ≤ ∑ _j∈Icc 1 H, L*H := by
      apply sum_le_sum
      intro j hj
      apply factor_count
      calc
        _ ≤ a^j := Nat.sub_le ..
        _ ≤ (2^L)^j := Nat.pow_le_pow_left size _
        _ = 2^(L*j) := (pow_mul ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L (mem_Icc.mp hj).2)
    _ = _ := by simp [Nat.card_Icc]

theorem two_count (a b R L : ℕ) (sa : a ≤ 2^L) (sb : b ≤ 2^L) :
    (twoFactors a b R).card ≤ (R+1)^2*(4*(L*R)) := by
  let box := range (R+1) ×ˢ range (R+1)
  apply (card_biUnion_le ..).trans
  calc
    _ ≤ ∑ _ij∈box, 4*(L*R) := by
      apply sum_le_sum
      intro ij hij
      obtain ⟨i,k⟩ := ij
      obtain ⟨ir,kr⟩ := mem_product.mp hij
      have est (a e : ℕ) (h : a ≤ 2^L) (he : e < R+1) : a^e ≤ 2^(L*R) := by
        calc
          _ ≤ (2^L)^e := Nat.pow_le_pow_left h _
          _ = 2^(L*e) := (pow_mul ..).symm
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L (by omega))
      have a' : a^i ≤ 2^(L*R) := est a i sa (mem_range.mp ir)
      have b' : b^k ≤ 2^(L*R) := est b k sb (mem_range.mp kr)
      have prod : a^i*b^k-1 ≤ 2^(2*(L*R)) := by
        rw [two_mul,pow_add]
        exact (Nat.sub_le ..).trans (Nat.mul_le_mul a' b')
      have dst : Nat.dist (a^i) (b^k) ≤ 2^(L*R) := by unfold Nat.dist; omega
      have bound := (card_union_le (a^i*b^k-1).primeFactors (Nat.dist (a^i) (b^k)).primeFactors).trans
        (Nat.add_le_add (factor_count prod) (factor_count dst))
      exact bound.trans (by omega)
    _ = _ := by simp [box,pow_two]

#print axioms one_mem
#print axioms rectangle_mem
#print axioms two_mem
#print axioms one_count
#print axioms two_count
end
end CunninghamChain.JonesOrderGrid
