import CunninghamJonesNormMask

/-! The product of the totients controls prime bases above the square-root threshold. -/
namespace CunninghamChain.JonesParameterScales
open Finset JonesOrderGrid Real
open scoped Classical
noncomputable section

def totientProduct (T : ℕ) := ∏ t∈parameters T, (jonesConstant t).totient

theorem totient_product_bounds (T : ℕ) :
    0<totientProduct T ∧ totientProduct T ≤ 2^(T*(T+1)) := by
  have parameter {t : ℕ} (h : t ∈ parameters T) :
      0<(jonesConstant t).totient ∧ (jonesConstant t).totient ≤ 2^T := by
    obtain ⟨rt,lo,odd⟩ := mem_filter.mp h
    obtain ⟨six,sz,_⟩ := parameter_size lo odd
    exact ⟨Nat.totient_pos.mpr (by omega), (Nat.totient_le _).trans
      (sz.trans (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (mem_range.mp rt))))⟩
  refine ⟨prod_pos (fun _ h => (parameter h).1),?_⟩
  calc
    totientProduct T ≤ ∏ _t∈parameters T, 2^T := prod_le_prod' fun _ h => (parameter h).2
    _ = 2^(T*(parameters T).card) := by simp [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ((card_filter_le ..).trans_eq (card_range _)))

theorem totient_support (T : ℕ) : totientPrimes T ⊆ (totientProduct T).primeFactors := by
  intro q h
  obtain ⟨t,ht,hq⟩ := mem_biUnion.mp h
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.mem_primeFactors.mpr ⟨pr,dv.trans (dvd_prod_of_mem _ ht),(totient_product_bounds T).1.ne'⟩

def largeTotientPrimes (T X : ℕ) := (totientPrimes T).filter fun q => X.sqrt<q

theorem large_prime_product (T X : ℕ) :
    X^(largeTotientPrimes T X).card ≤ 2^(2*(T*(T+1))) := by
  let S := largeTotientPrimes T X
  have sub : S ⊆ (totientProduct T).primeFactors := (filter_subset ..).trans (totient_support T)
  have dv : (∏ q∈S,q) ∣ totientProduct T :=
    (prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  have prod := (Nat.le_of_dvd (totient_product_bounds T).1 dv).trans (totient_product_bounds T).2
  calc
    X^S.card = ∏ _q∈S,X := by simp
    _ ≤ ∏ q∈S,q^2 := prod_le_prod' fun _ h => (Nat.sqrt_lt'.mp (mem_filter.mp h).2).le
    _ = (∏ q∈S,q)^2 := by rw [prod_pow]
    _ ≤ (2^(T*(T+1)))^2 := Nat.pow_le_pow_left prod 2
    _ = _ := by rw [←pow_mul,Nat.mul_comm (T*(T+1)) 2]

theorem large_prime_weight (T X : ℕ) (hx : 0<X) :
    (largeTotientPrimes T X).card*log X ≤ 2*(T:ℝ)*(T+1)*log 2 := by
  have xp : (0:ℝ)<X := by exact_mod_cast hx
  have raw : (X:ℝ)^(largeTotientPrimes T X).card ≤ (2:ℝ)^(2*(T*(T+1))) := by
    exact_mod_cast large_prime_product T X
  have logbound := log_le_log (pow_pos xp _) raw
  rw [log_pow,log_pow] at logbound
  push_cast at logbound
  linarith only [logbound]

theorem outside_weighted_count (U T X : ℕ) :
    (badOutside T X (candidates U T)).card ≤ (badBases U X).card+(X.sqrt+1)+(largeTotientPrimes T X).card := by
  have cover : totientPrimes T ⊆ range (X.sqrt+1) ∪ largeTotientPrimes T X := by
    intro q hq
    by_cases lo : q≤X.sqrt
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,by omega⟩)
  have cnt := (card_le_card cover).trans (card_union_le ..)
  rw [card_range] at cnt
  have bd := (card_le_card (comparison U T X)).trans (card_union_le ..)
  omega

#print axioms totient_product_bounds
#print axioms totient_support
#print axioms large_prime_product
#print axioms large_prime_weight
#print axioms outside_weighted_count
end
end CunninghamChain.JonesParameterScales
