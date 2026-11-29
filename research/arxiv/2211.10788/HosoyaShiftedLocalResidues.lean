import HosoyaShiftedPrimeIncidences

/-! Reduced residues contributing to each local factor. Nonunit residue
classes contribute at most one sampled prime each. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset PolynomialEscape.PrimeInputs IndexDivisors
open CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture
noncomputable section

def hit (c r d q n : ℕ) := q∣n+c ∧ q∣lucasFibonacciSum (r+d*(n+c))
instance (c r d q n : ℕ) : Decidable (hit c r d q n) := by unfold hit;infer_instance

theorem periodic_hit {q : ℕ} (qp : q.Prime) (c r d : ℕ) :
    Function.Periodic (hit c r d q) (modulus q) := by
  intro n
  apply propext
  have qM : q∣modulus q := dvd_mul_right ..
  have rank : returnRank q∣d*modulus q := dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have fib := (returnRank_spec qp).2.trans (Nat.fib_dvd _ _ rank)
  unfold hit
  rw [show n+modulus q+c=n+c+modulus q by omega,
    show r+d*(n+c+modulus q)=(r+d*(n+c))+d*modulus q by ring,
    lucasFibonacciSum_dvd_shift_iff fib,←Nat.dvd_add_iff_left qM]

def hitResidues (c r d q : ℕ) := (range (modulus q)).filter (hit c r d q)

def localDensity (c r d q : ℕ) : ℝ :=
  if q.Prime then (((hitResidues c r d q).filter (·.Coprime (modulus q))).card:ℝ)/(modulus q).totient else 0

private theorem one_class (x M a : ℕ) (mp : 0<M) (lt : a<M) :
    |(((x.primesLE.filter fun n => n%M=a).card):ℝ)-
      (if a.Coprime M then (x.primeCounting:ℝ)/M.totient else 0)|≤E x M+1 := by
  let _ : NeZero M := ⟨mp.ne'⟩
  have eq (n : ℕ) : n%M=a ↔ (n:ZMod M)=(a:ZMod M) := by
    rw [ZMod.natCast_eq_natCast_iff]
    change n%M=a ↔ n%M=a%M
    rw [Nat.mod_eq_of_lt lt]
  by_cases cop : a.Coprime M
  · rw [if_pos cop]
    let u := ZMod.unitOfCoprime a cop
    have e : (x.primesLE.filter fun n => n%M=a).card=x.primeCountingMod M u := by
      unfold Nat.primeCountingMod
      congr 1
      ext n
      simp only [mem_filter,Nat.mem_primesLE,mem_range,Nat.lt_succ_iff,and_assoc,eq,
        show (u:ZMod M)=(a:ZMod M) from ZMod.coe_unitOfCoprime ..]
    rw [e]
    exact (le_ciSup_of_le (Finite.bddAbove_range _) u le_rfl : _≤E x M).trans (le_add_of_nonneg_right zero_le_one)
  rw [if_neg cop,sub_zero,abs_of_nonneg (by positivity)]
  have one : (x.primesLE.filter fun n => n%M=a).card≤1 := by
    apply card_le_one.mpr
    intro p hp t ht
    obtain ⟨px,pa⟩ := mem_filter.mp hp
    obtain ⟨tx,ta⟩ := mem_filter.mp ht
    have pp := (Nat.mem_primesLE.mp px).2
    have tp := (Nat.mem_primesLE.mp tx).2
    have pm : p∣M := by
      by_contra no
      apply cop
      apply (ZMod.isUnit_iff_coprime a M).mp
      rw [←(eq p).mp pa]
      exact (ZMod.isUnit_iff_coprime p M).mpr (pp.coprime_iff_not_dvd.mpr no)
    exact (Nat.prime_dvd_prime_iff_eq pp tp).mp (((show p≡t [MOD M] from pa.trans ta.symm).dvd_iff pm).mp (dvd_refl p))
  linarith [show ((x.primesLE.filter fun n => n%M=a).card:ℝ)≤1 by exact_mod_cast one,E_nonneg x M mp]

theorem local_error (x c r d q : ℕ) (qp : q.Prime) :
    |((seedHits x c r d q).card:ℝ)-x.primeCounting*localDensity c r d q| ≤
      (modulus q:ℝ)*(E x (modulus q)+1) := by
  let M := modulus q
  let A := hitResidues c r d q
  have mp : 0<M := Nat.mul_pos qp.pos (returnRank_spec qp).1
  have test (n : ℕ) : n%M∈A ↔ hit c r d q n := by
    simp only [A,hitResidues,mem_filter,mem_range]
    rw [(periodic_hit qp c r d).map_mod_nat]
    exact and_iff_right (Nat.mod_lt _ mp)
  have card : ∑ a∈A,(x.primesLE.filter fun n => n%M=a).card=(seedHits x c r d q).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext n
    simp only [seedHits,mem_filter,test,hit]
  have model : ∑ a∈A,(if a.Coprime M then (x.primeCounting:ℝ)/M.totient else 0)=
      x.primeCounting*localDensity c r d q := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,localDensity,if_pos qp]
    change _=x.primeCounting*(((A.filter (·.Coprime M)).card:ℝ)/M.totient)
    ring
  rw [←model,←card,Nat.cast_sum,←sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs ..
    _ ≤ ∑ _a∈A,(E x M+1) := sum_le_sum fun a ha => one_class x M a mp (mem_range.mp (mem_filter.mp ha).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have bound : A.card≤M := (card_le_card (filter_subset ..)).trans_eq (card_range M)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by linarith [E_nonneg x M mp])

#print axioms periodic_hit
#print axioms local_error
end
end Arxiv.«2211.10788».ShiftedPrimeTails
