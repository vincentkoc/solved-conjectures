import ThetaPrimorialPrimeRows
import ThetaShortDivisorSharpness

/-! Sharpness of the rational-arc row count at primes in the difficult class modulo eight. -/
namespace Arxiv.«2501.03234».ThetaPrimeRowSharpness
open Finset Real ThetaPrimorialPrimeRows ThetaShortDivisorSharpness ThetaHorizontalRationalArcs
open ThetaShortDivisorEuler
noncomputable section

/-- The residue-one specialization of the polynomial bound in Linnik's theorem. -/
def LeastPrimeOne := ∃ L : ℕ,0<L ∧ ∀ m : ℕ,2 ≤ m → ∃ p : ℕ,p.Prime ∧ p ≡ 1 [MOD m] ∧ p ≤ m^L

theorem prime_rows {c : ℝ} (hc : 0≤c) (hc' : c<1/2) (K P : ℕ) :
    ∃ k≥K,∃ p>P,p.Prime ∧ p%8=1 ∧ (2^k)^2<p ∧
      ((2:ℝ)^k)^c ≤ ((flagged p 1 (2^k) 1 1).card:ℝ) := by
  obtain ⟨k,hk,n,hn,_,hcard⟩ := obstruction hc hc' K
  let R := 2^k
  have hR : 0<R := Nat.two_pow_pos _
  have hm : modulus n R≠0 := by unfold modulus;positivity
  obtain ⟨p,hp,hP,hclass⟩ := Nat.exists_prime_gt_modEq_one P hm
  obtain ⟨hp₈,hR'⟩ := congruence hp hclass
  refine ⟨k,hk,p,hP,hp,hp₈,hR',hcard.trans ?_⟩
  exact_mod_cast card_le_card (inject hclass)

theorem window (hl : LeastPrimeOne) {B c : ℝ} (hB : 0<B) (hc : 0≤c) (hc' : c<1/2) (K : ℕ) :
    ∃ k≥K,∃ p : ℕ,p.Prime ∧ p%8=1 ∧ (2^k)^2<p ∧ log (p:ℝ)≤B*((k:ℝ)+1)^2 ∧
      ((2:ℝ)^k)^c ≤ ((flagged p 1 (2^k) 1 1).card:ℝ) := by
  obtain ⟨L,hL,H⟩ := hl
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  let b := B/(2*(L:ℝ))
  have hb : 0<b := by dsimp [b];positivity
  obtain ⟨K',hK'⟩ := exists_nat_ge (3/b)
  obtain ⟨k,hk,n,hn,hlog,hcard⟩ := arbitrary_budget hb hc hc' (max K K')
  let R := 2^k
  have hR : 0<R := Nat.two_pow_pos _
  have hm : 2 ≤ modulus n R := by unfold modulus;have := Nat.mul_le_mul hn (Nat.one_le_pow 2 R hR);nlinarith
  obtain ⟨p,hp,hclass,hp'⟩ := H _ hm
  obtain ⟨hp₈,hR'⟩ := congruence hp hclass
  refine ⟨k,(le_max_left ..).trans hk,p,hp,hp₈,hR',?_,hcard.trans ?_⟩
  · let x := (k:ℝ)+1
    have hx : 0<x := by dsimp [x];positivity
    have hk' : K'≤k := (le_max_right ..).trans hk
    have h₁ : 3≤x*b := (div_le_iff₀ hb).mp (hK'.trans (by
      have he : (K':ℝ)≤(k:ℝ) := by exact_mod_cast hk'
      dsimp [x];linarith))
    have h₂ : log 2≤1 := by linarith only [log_two_lt_d9]
    have h₃ : log 8≤3 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num;linarith
    have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
    have hR' : (R:ℝ)≠0 := by exact_mod_cast hR.ne'
    have h₄ : log (modulus n R:ℝ)≤2*b*x^2 := by
      simp only [modulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [log_mul (mul_ne_zero (by norm_num) hn') (pow_ne_zero _ hR'),log_mul (by norm_num) hn',log_pow]
      simp only [R,Nat.cast_pow,Nat.cast_ofNat,log_pow]
      change log (n:ℝ)≤b*x^2 at hlog
      have h₅ := mul_le_mul_of_nonneg_right h₁ hx.le
      have h₆ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k)
      dsimp only [x] at h₅ hlog ⊢
      nlinarith only [h₃,h₅,h₆,hlog,Nat.cast_nonneg (α:=ℝ) k]
    have h₇ := log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<p)
      (by exact_mod_cast hp' : (p:ℝ)≤(modulus n R:ℝ)^L)
    rw [log_pow] at h₇
    apply h₇.trans ((mul_le_mul_of_nonneg_left h₄ hL'.le).trans_eq ?_)
    dsimp [b,x];field_simp
  · exact_mod_cast card_le_card (inject hclass)

#print axioms prime_rows
#print axioms window
end
end Arxiv.«2501.03234».ThetaPrimeRowSharpness
