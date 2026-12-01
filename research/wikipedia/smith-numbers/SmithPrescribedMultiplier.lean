import FormalConjectures.Wikipedia.SmithNumber
import SmithRepunitCyclotomicFactors

/-! McDaniel's prime-factor digit bound leaves room for an arbitrary prescribed multiplier. -/

set_option pp.fullNames true

namespace SmithNumber.MultipleCounts

abbrev factorDigits := primeFactorsDigitSum 10

structure DigitInput : Prop where
  budget (m : ℕ) (hm : 0 < m) : 2^m.primeFactorsList.length * 10^(factorDigits m) ≤ m^9
  complement {u n : ℕ} (hu : 0 < u) (h : u ≤ 10^n) : digitSum 10 (u*nines n) = 9*n
  zeros (m b : ℕ) : digitSum 10 (m*10^b) = digitSum 10 m

theorem digits_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    factorDigits (a*b) = factorDigits a + factorDigits b := by
  simp [factorDigits,primeFactorsDigitSum,((Nat.perm_primeFactorsList_mul ha hb).map _).sum_eq]

theorem digits_two_ten (i b : ℕ) : factorDigits (2^i * 10^b) = 2*i + 7*b := by
  rw [digits_mul (by positivity) (by positivity)]
  have rep (p : ℕ) (hp : p.Prime) (j : ℕ) : factorDigits (p^j)=j*digitSum 10 p := by
    simp [factorDigits,primeFactorsDigitSum,hp.primeFactorsList_pow]
  rw [show 10^b = 2^b*5^b by rw [←mul_pow];norm_num,digits_mul (by positivity) (by positivity),
    rep _ Nat.prime_two,rep _ Nat.prime_two,rep _ Nat.prime_five]
  simp [digitSum]
  omega

theorem available {n u H : ℕ} (B : DigitInput) (hn : 0 < n) (hu : 0 < u) (small : u ≤ 2^H)
    (room : 9*H+70 ≤ (nines n).primeFactorsList.length) :
    21+factorDigits u+factorDigits (nines n) < 9*n := by
  have pow : 1 < 10^n := Nat.one_lt_pow (by omega) (by decide)
  have mpos : 0 < nines n := by unfold nines;omega
  have mlt : nines n < 10^n := by unfold nines;omega
  have U := B.budget u hu
  have M := B.budget (nines n) mpos
  have uq : 10^(factorDigits u) ≤ u^9 := (Nat.le_mul_of_pos_left _ (by positivity)).trans U
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
  calc
    10^(21+factorDigits u+factorDigits (nines n))
        = (10^21 * 10^(factorDigits u))*10^(factorDigits (nines n)) := by simp [pow_add]
    _ ≤ (2^70 * (2^H)^9)*10^(factorDigits (nines n)) := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (uq.trans (Nat.pow_le_pow_left small 9)))
    _ = 2^(9*H+70)*10^(factorDigits (nines n)) := by rw [pow_add,show 9*H=H*9 by omega,pow_mul];ring
    _ ≤ (nines n)^9 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) room)).trans M
    _ < 10^(9*n) := by rw [Nat.mul_comm 9 n,pow_mul]; exact Nat.pow_lt_pow_left mlt (by decide)

theorem seed_multiplier {n u H : ℕ} (B : DigitInput) (hn : 0 < n) (hu : 0 < u) (small : u ≤ 2^H)
    (room : 9*H+70 ≤ (nines n).primeFactorsList.length) :
    ∃ i b : ℕ, i ≤ 6 ∧ b ≤ 2*n ∧ IsSmithNumber 10 (nines n * (u * (2^i * 10^b))) ∧
      nines n * (u * (2^i * 10^b)) ≤ 10^(4*n) := by
  have slack := available B hn hu small room
  obtain ⟨i,b,hi,hb⟩ : ∃ i b, i ≤ 6 ∧
      factorDigits u + factorDigits (nines n) + (2*i+7*b) = 9*n := by
    let gap := 9*n-factorDigits u-factorDigits (nines n)
    let i := 4*gap%7
    refine ⟨i,(gap-2*i)/7,by dsimp [i];omega,?_⟩
    dsimp [i,gap]
    omega
  have pos : 1 < nines n := by
    have := Nat.pow_le_pow_right (by decide : 0<10) (show 1 ≤ n by omega)
    unfold nines
    omega
  have low : 2^(nines n).primeFactorsList.length ≤ nines n := by
    apply le_trans _ (Nat.prod_primeFactorsList (show nines n ≠ 0 by omega)).le
    generalize h : (nines n).primeFactorsList = ps
    have primes : ∀ p ∈ ps, 2 ≤ p := by
      intro p hp
      exact (Nat.prime_of_mem_primeFactorsList (h.symm ▸ hp)).two_le
    clear h
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ]
      exact (Nat.mul_le_mul (ih (fun q hq => primes q (.tail _ hq))) (primes p (.head _))).trans_eq (Nat.mul_comm ..)
  have core : u*2^i ≤ 10^n := calc
    _ ≤ 2^H*2^i := Nat.mul_le_mul_right _ small
    _ = 2^(H+i) := (pow_add ..).symm
    _ ≤ 2^(nines n).primeFactorsList.length := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := low.trans (Nat.sub_le _ _)
  have mz : nines n ≠ 0 := by omega
  have ub : b ≤ 2*n := by omega
  let x := nines n * (u * (2^i * 10^b))
  have form : x = ((u*2^i)*nines n)*10^b := by dsimp [x];ring
  have factors : factorDigits x = 9*n := by
    dsimp [x]
    rw [digits_mul mz (by positivity),digits_mul hu.ne' (by positivity),digits_two_ten]
    omega
  have digit : digitSum 10 x = 9*n := by
    rw [form,B.zeros,B.complement (by positivity) core]
  have xgt : 1 < x := pos.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have ncomp : ¬x.Prime := by
    by_cases z : u*(2^i*10^b)=1
    · have one : u=1 ∧ i=0 ∧ b=0 := by simpa using z
      obtain ⟨rfl,rfl,rfl⟩ := one
      have h := available B hn (by decide : 0<1) small room
      omega
    · exact Nat.not_prime_mul (by omega) z
  refine ⟨i,b,hi,ub,⟨by decide,⟨xgt,ncomp⟩,digit.trans factors.symm⟩,?_⟩
  change x ≤ _
  rw [form]
  calc
    _ ≤ (10^n*10^n)*10^(2*n) := Nat.mul_le_mul (Nat.mul_le_mul core (Nat.sub_le _ _)) (Nat.pow_le_pow_right (by decide) ub)
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega

#print axioms SmithNumber.MultipleCounts.digits_mul
#print axioms SmithNumber.MultipleCounts.digits_two_ten
#print axioms SmithNumber.MultipleCounts.available
#print axioms SmithNumber.MultipleCounts.seed_multiplier

end SmithNumber.MultipleCounts
