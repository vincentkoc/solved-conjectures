import Mathlib

/-! Congruence classes reserving rank while excluding the second odd-index fibre. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation

def testLevel (q k : ℕ) := q^(k+8)
def rankProgression (q k : ℕ) := 55*(q^k*testLevel q k)

theorem rank_progression_budget {q : ℕ} (pr : q.Prime) (k : ℕ) :
    2*(rankProgression q k).totient < testLevel q k*(testLevel q k).totient := by
  have lo : 128≤q^7 := Nat.pow_le_pow_left pr.two_le 7
  have qp : 0<q^k := pow_pos pr.pos _
  have t : (testLevel q k).totient=q^k*q^7*(q-1) := by
    rw [testLevel,show k+8=(k+7)+1 by omega,Nat.totient_prime_pow_succ pr,pow_add]
  have g : 110*q^k < (testLevel q k).totient := by
    rw [t]
    have b := Nat.mul_le_mul_left (q^k) lo
    have c := Nat.mul_le_mul_left (q^k*q^7) (show 1≤q-1 by have := pr.two_le;omega)
    nlinarith only [b,c,qp]
  have e := Nat.mul_lt_mul_of_pos_right g (show 0<testLevel q k by exact pow_pos pr.pos _)
  have f := Nat.totient_le (rankProgression q k)
  unfold rankProgression at f ⊢
  nlinarith only [f,e]

theorem reserve_rank_power {q a b r i : ℕ} (pr : q.Prime) (rn : r≠0) (in0 : i≠0)
    (div : q^(a+b)∣r*i) (missing : ¬ q^b∣i) : q^a∣r := by
  have h := (pr.pow_dvd_iff_le_factorization (mul_ne_zero rn in0)).mp div
  rw [Nat.factorization_mul rn in0,Finsupp.add_apply] at h
  apply (pr.pow_dvd_iff_le_factorization rn).mpr
  rw [pr.pow_dvd_iff_le_factorization in0] at missing
  omega

theorem progression_signs {p D : ℕ} [hp : Fact p.Prime] (large : 11<p) (odd : Odd D)
    (div : 55∣D) (yes : D∣p-1) (no : ¬4*D∣p-1) :
    IsSquare (5:ZMod p) ∧ ¬IsSquare (11:ZMod p) := by
  have d55 := div.trans yes
  have cop : D.Coprime 4 := by
    change D.Coprime (2^2)
    exact odd.coprime_two_left.symm.pow_right _
  have no4 : ¬4∣p-1 := fun h => no (cop.symm.mul_dvd_of_dvd_of_dvd h yes)
  have podd := hp.out.odd_of_ne_two (by omega)
  have mod2 := Nat.odd_iff.mp podd
  have r5 : p%(4*5)=11 := by omega
  have r11 : p%(4*11)=23 := by omega
  have j5 : jacobiSym (5:ℕ) p=1 := by
    rw [jacobiSym.mod_right' 5 podd,r5];norm_num
  have j11 : jacobiSym (11:ℕ) p= -1 := by
    rw [jacobiSym.mod_right' 11 podd,r11];norm_num
  exact ⟨by simpa using ZMod.isSquare_of_jacobiSym_eq_one j5,
    by simpa using ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp j11⟩

#print axioms rank_progression_budget
#print axioms reserve_rank_power
#print axioms progression_signs
end Arxiv.«2211.10788».PrimeIndexSeparation
