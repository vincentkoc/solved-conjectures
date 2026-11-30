import CunninghamJonesCyclotomicLayerCounts
import CunninghamJonesConjugateMaskPacking
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Exceptional parameters on all divisors of a growing power of a fixed odd base. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial
open scoped Polynomial Classical
noncomputable section

def towerPairs (D E T : ℕ) :=
  (D^E).divisors.biUnion (fun j => (exceptional j T).image (Prod.mk j))

theorem mem_towerPairs {D E T j t : ℕ} : (j,t)∈towerPairs D E T ↔
    j∈(D^E).divisors ∧ t≤T ∧ bad t j := by
  simp [towerPairs,exceptional]

theorem tower_divisors (D E : ℕ) (hd : 0<D) :
    (D^E).divisors.card ≤ D.divisors.card*(E+1)^D.primeFactors.card := by
  cases E with
  | zero => simp [hd.ne']
  | succ E =>
    rw [Nat.card_divisors (pow_ne_zero _ hd.ne'),Nat.card_divisors hd.ne',Nat.primeFactors_pow_succ]
    calc _ ≤ ∏ p∈D.primeFactors, (D.factorization p+1)*(E+1+1) := by
               apply prod_le_prod'
               intro p _
               simp [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
               nlinarith
         _ = _ := by rw [prod_mul_distrib,prod_const]

theorem tower_factor_count {D E s j : ℕ} (hd : 0<D) (odd : Odd D)
    (hs : 0<s) (cover : D∣2^s-1) (mem : j∈(D^E).divisors) :
    (localFactors j).card≤1+(2^s-1)*D.divisors.card*(E+1)^D.primeFactors.card := by
  have jd := Nat.dvd_of_mem_divisors mem
  have b := smooth_factor_count (Nat.pos_of_mem_divisors mem) hs ((odd.pow).of_dvd_nat jd) (fun p hp =>
    ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans jd)).trans cover)
  have sub := Nat.divisors_subset_of_dvd (pow_ne_zero E hd.ne') jd
  exact b.trans (by rw [Nat.mul_assoc];gcongr;exact (card_le_card sub).trans (tower_divisors D E hd))

theorem tower_count {D E s : ℕ} (hd : 0<D) (odd : Odd D)
    (hs : 0<s) (cover : D∣2^s-1) (T : ℕ) :
    (towerPairs D E T).card ≤ 72*(Nat.log 2 T+1)*(D^E+2)^4*
      2^(1+(2^s-1)*D.divisors.card*(E+1)^D.primeFactors.card) := by
  let J := D^E
  let L := Nat.log 2 T+1
  let R := 1+(2^s-1)*D.divisors.card*(E+1)^D.primeFactors.card
  let K := 72*L*(J+2)^3*2^R
  have one (j : ℕ) (h : j∈J.divisors) : ((exceptional j T).image (Prod.mk j)).card≤K := by
    have le := Nat.divisor_le h
    have fc := tower_factor_count hd odd hs cover h
    have inc : (j+1)*(j+2)≤(J+2)^3 := by
      calc _ ≤ (J+2)*(J+2) := by gcongr; omega
           _ ≤ _ := by nlinarith only [Nat.le_mul_of_pos_right ((J+2)^2) (show 0<J+2 by omega)]
    apply card_image_le.trans ((local_mask_count (Nat.pos_of_mem_divisors h) T).trans ?_)
    change 64*(j+2)^3+L*(8*(j+1))*(j+2)*2^(localFactors j).card≤K
    have first : 64*(j+2)^3≤64*L*(J+2)^3*2^R := by
      have l : 1≤L := Nat.le_add_left 1 _
      have v := Nat.mul_le_mul (Nat.mul_le_mul_left 64 l) (Nat.pow_le_pow_left (show j+2≤J+2 by omega) 3)
      exact (by simpa using v : 64*(j+2)^3≤_).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have second := Nat.mul_le_mul (Nat.mul_le_mul_left (8*L) inc) (Nat.pow_le_pow_right (by decide : 0<2) fc)
    dsimp only [K]
    nlinarith only [first,second]
  have total := (card_biUnion_le (s:=J.divisors) (t:=fun j => (exceptional j T).image (Prod.mk j))).trans (sum_le_sum one)
  simp only [sum_const,smul_eq_mul] at total
  apply total.trans
  have size := (Nat.card_divisors_le_self J).trans (show J≤J+2 by omega)
  calc _ ≤ (J+2)*K := Nat.mul_le_mul_right K size
       _ = _ := by dsimp [K,J,L,R];ring

#print axioms mem_towerPairs
#print axioms tower_count
end
end CunninghamChain.JonesFactorCounting
