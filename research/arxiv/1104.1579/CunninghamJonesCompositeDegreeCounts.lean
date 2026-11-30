import CunninghamJonesCompositeDegreeBlocks

/-! A positive lower density of odd composite degrees with a large good prime divisor. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical Topology
noncomputable section

private theorem block_injective {k n i : ℕ} {L : ℕ→ℕ} (kp : 0 < k) (hi : i < n/k) :
    Set.InjOn (fun z : ℕ×ℕ => z.1*z.2) ↑(cofactorBlock i ×ˢ divisorPrimeBand L n (4*n-i-1)) := by
  rintro ⟨m,q⟩ hm ⟨m',q'⟩ hm' eq
  obtain ⟨a,b⟩ := mem_product.mp hm
  obtain ⟨c,d⟩ := mem_product.mp hm'
  obtain ⟨mp,_,pr,_,lt,_⟩ := degree_block_data kp hi a b
  obtain ⟨mp',_,pr',_,lt',_⟩ := degree_block_data kp hi c d
  obtain ⟨rfl,rfl⟩ := large_factor_unique pr.1 pr'.1 lt lt' (by omega) (by omega) eq
  rfl

theorem degree_block_card {k n i : ℕ} {L : ℕ→ℕ} (kp : 0 < k) (hi : i < n/k) :
    (degreeBlock L n i).card=4^i*(divisorPrimeBand L n (4*n-i-1)).card := by
  rw [degreeBlock,card_image_of_injOn (block_injective kp hi),card_product,cofactor_block_card]

private theorem block_disjoint {k n i j : ℕ} {L : ℕ→ℕ} (kp : 0 < k)
    (hi : i < n/k) (hj : j < n/k) (ne : i≠j) : Disjoint (degreeBlock L n i) (degreeBlock L n j) := by
  apply disjoint_left.mpr
  rintro x ha hb
  obtain ⟨⟨m,q⟩,p,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨m',q'⟩,p',eq⟩ := mem_image.mp hb
  obtain ⟨a,b⟩ := mem_product.mp p
  obtain ⟨c,d⟩ := mem_product.mp p'
  obtain ⟨mp,_,pr,_,lt,_⟩ := degree_block_data kp hi a b
  obtain ⟨mp',_,pr',_,lt',_⟩ := degree_block_data kp hj c d
  have same := (large_factor_unique pr.1 pr'.1 lt lt' (by omega) (by omega) eq.symm).1
  exact ne (cofactor_block_unique a (same ▸ c))

def compositePool (k : ℕ) (L : ℕ→ℕ) (X : ℕ) := (range (X+1)).filter (compositeDegree k L)

theorem composite_grid_lower {k : ℕ} (kp : 0 < k) {L : ℕ→ℕ} (growth : Tendsto L atTop atTop) :
    ∀ᶠ n : ℕ in atTop,4^(4*n)≤512*k*(compositePool k L (4^(4*n))).card := by
  filter_upwards [divisor_band_lower growth,eventually_ge_atTop k] with n prime kn
  let I := range (n/k)
  let D := I.biUnion (degreeBlock L n)
  have sub : D⊆compositePool k L (4^(4*n)) := by
    intro x hx
    obtain ⟨i,hi,block⟩ := mem_biUnion.mp hx
    obtain ⟨⟨m,q⟩,mem,rfl⟩ := mem_image.mp block
    obtain ⟨a,b⟩ := mem_product.mp mem
    obtain ⟨mp,odd,pr,pow,_,cap⟩ := degree_block_data kp (mem_range.mp hi) a b
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le cap),m,q,mp,odd,pr,pow,rfl⟩
  have cards : D.card=∑ i∈I,(degreeBlock L n i).card := by
    apply card_biUnion
    intro i hi j hj ne
    exact block_disjoint kp (mem_range.mp hi) (mem_range.mp hj) ne
  have each (i : ℕ) (hit : i∈I) : 4^(4*n)≤256*n*(degreeBlock L n i).card := by
    have hi : i < n/k := mem_range.mp hit
    have ineq : i < n := hi.trans_le (Nat.div_le_self ..)
    have p := prime (4*n-i-1) (by omega) (by omega)
    rw [degree_block_card kp hi]
    calc 4^(4*n) = 4^(i+1)*4^(4*n-i-1) := by rw [←pow_add];congr 1;omega
         _ ≤ 4^(i+1)*(64*n*(divisorPrimeBand L n (4*n-i-1)).card) := Nat.mul_le_mul_left _ p
         _ = _ := by rw [pow_succ];ring
  have all := sum_le_sum each
  rw [sum_const,←Finset.mul_sum,←cards] at all
  simp only [I,card_range] at all
  change (n/k) • (4^(4*n):ℕ) ≤ 256*n*D.card at all
  rw [nsmul_eq_mul] at all
  have ip : 0 < n/k := Nat.div_pos kn kp
  have sz : n≤2*(n/k)*k := by
    have eq := Nat.div_add_mod n k
    have modlt := Nat.mod_lt n kp
    have lk := Nat.mul_le_mul_right k (show 1≤n/k by omega)
    nlinarith only [eq,modlt,lk]
  apply Nat.le_of_mul_le_mul_left _ ip
  calc (n/k)*4^(4*n) ≤ 256*n*D.card := all
       _ ≤ 256*(2*(n/k)*k)*(compositePool k L (4^(4*n))).card :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ sz) (card_le_card sub)
       _ = _ := by ring

theorem composite_pool_lower {k : ℕ} (kp : 0 < k) {L : ℕ→ℕ} (growth : Tendsto L atTop atTop) :
    ∀ᶠ X : ℕ in atTop,X≤131072*k*(compositePool k L X).card := by
  obtain ⟨N,ok⟩ := eventually_atTop.mp (composite_grid_lower kp growth)
  filter_upwards [eventually_ge_atTop (256^N),eventually_ge_atTop (1:ℕ)] with X big pos
  let n := Nat.log 256 X
  have nb : N≤n := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr big
  have lo : 4^(4*n)≤X := by simpa [pow_mul,n] using Nat.pow_log_le_self 256 (by omega : X≠0)
  have hi : X≤256*4^(4*n) := by
    have b := (Nat.lt_pow_succ_log_self (by decide : 1<256) X).le
    simpa only [pow_succ,pow_mul,show (4:ℕ)^4=256 by decide,n,Nat.mul_comm 256] using b
  have inc : compositePool k L (4^(4*n))⊆compositePool k L X := by
    apply filter_subset_filter
    exact range_mono (by omega)
  exact hi.trans ((Nat.mul_le_mul_left 256 ((ok n nb).trans
    (Nat.mul_le_mul_left _ (card_le_card inc)))).trans_eq (by ring))

#print axioms composite_pool_lower
end
end CunninghamChain.JonesFactorCounting
