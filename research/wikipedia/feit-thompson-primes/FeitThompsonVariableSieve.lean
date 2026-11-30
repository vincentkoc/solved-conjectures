import FeitThompsonLocalResidues
import research.arxiv.«1104.1579».CunninghamSelbergSieve
import Batteries.Tactic.OpenPrivate

/-! # A finite upper sieve with the actual cyclotomic root counts -/

open Finset Real CunninghamChain
namespace FeitThompsonPrimeConjecture.PrimeRows

open private smallSubsets half_mass centered_local twoLevel selberg_bound from
  research.arxiv.«1104.1579».CunninghamSelbergSieve

/-- Local multiplicities may vary with the auxiliary prime. The exponent
in the truncation only uses their common upper bound. -/
theorem variable_sieve {z N K : ℕ} (hK : 0<K) (hz : 1<z) (hy : (z^(4*K))^4 ≤ N)
    (Q : Finset ℕ) (R : (ℓ : ℕ) → Finset (ZMod ℓ)) (A : Finset ℕ)
    (hQ : ∀ ℓ ∈ Q, ℓ.Prime ∧ ℓ≤z ∧ (R ℓ).card ≤ K ∧ 2*K<ℓ)
    (hA : A ⊆ range N) (avoid : ∀ n ∈ A, ∀ ℓ ∈ Q, (n:ZMod ℓ) ∉ R ℓ) :
    (A.card:ℝ) * ∏ ℓ ∈ Q, (1+((R ℓ).card:ℝ)/((ℓ:ℝ)-(R ℓ).card)) ≤ 6*N := by
  classical
  let k (ℓ : ℕ) := (R ℓ).card
  let h (ℓ : ℕ) := (k ℓ:ℝ)/((ℓ:ℝ)-k ℓ)
  let v (ℓ : ℕ) := twoLevel (R ℓ) (-1) (h ℓ)
  let y := z^(4*K)
  let D := smallSubsets Q y
  let G := ∑ T ∈ D, ∏ ℓ ∈ T, h ℓ
  have facts {ℓ : ℕ} (hl : ℓ∈Q) : k ℓ ≤ K ∧ 2*k ℓ < ℓ := by
    obtain ⟨_,_,a,b⟩ := hQ ℓ hl
    exact ⟨a, by dsimp [k]; omega⟩
  have pos {ℓ : ℕ} (hl : ℓ∈Q) : 0<(ℓ:ℝ)-k ℓ := by
    have := (facts hl).2
    exact sub_pos.mpr (by exact_mod_cast (by omega : k ℓ < ℓ))
  have nn {ℓ : ℕ} (hl : ℓ∈Q) : 0 ≤ h ℓ := div_nonneg (Nat.cast_nonneg _) (pos hl).le
  have ybig : 1<y := one_lt_pow₀ hz (by omega)
  have localMoment (ℓ : ℕ) (hl : ℓ∈Q) :
      h ℓ/(1+h ℓ)*log ℓ ≤ K*(log ℓ/ℓ) := by
    have lpos : (0:ℝ)<ℓ := by exact_mod_cast (hQ ℓ hl).1.pos
    have denom := (pos hl).ne'
    have fac : h ℓ/(1+h ℓ)=(k ℓ:ℝ)/ℓ := by
      dsimp only [h]
      field_simp [denom, lpos.ne']
      <;> ring
    rw [fac]
    calc
      _ = k ℓ*(log ℓ/ℓ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (facts hl).1)
        (div_nonneg (log_natCast_nonneg _) lpos.le)
  have moment := sum_le_sum localMoment
  rw [←mul_sum] at moment
  have logbd := sieve_sum_log_div_prime_le z (by omega) Q fun ℓ hl =>
    ⟨(hQ ℓ hl).1,(hQ ℓ hl).2.1⟩
  have em := half_mass Q h y ybig (fun ℓ hl => (hQ ℓ hl).1.pos) (fun _ hl => nn hl) (by
    dsimp only [y]
    rw [Nat.cast_pow,log_pow]
    push_cast
    nlinarith only [moment,mul_le_mul_of_nonneg_left logbd (Nat.cast_nonneg (α:=ℝ) K)])
  have hG : 1 ≤ G := by
    have hem : ∅ ∈ D := by simp [D,smallSubsets,ybig.le]
    simpa only [prod_empty] using (single_le_sum (s:=D) (f:=fun T => ∏ ℓ ∈ T, h ℓ)
      (fun T hT => prod_nonneg fun ℓ hl => nn (mem_powerset.mp (mem_filter.mp hT).1 hl)) hem)
  have hs := selberg_bound N y Q (fun ℓ hl => (hQ ℓ hl).1) v h (fun ℓ hl => by
    let : NeZero ℓ := ⟨(hQ ℓ hl).1.ne_zero⟩
    exact centered_local (R ℓ) rfl (facts hl).2) A hA
    (fun n hn ℓ hl => if_neg (avoid n hn ℓ hl))
  change (A.card:ℝ)*G^2 ≤ N*G+2*(y:ℝ)^4 at hs
  have level : (y:ℝ)^4 ≤ N := by exact_mod_cast hy
  have small : (A.card:ℝ)*G ≤ 3*N := by
    apply le_of_mul_le_mul_right (a:=G)
    · nlinarith only [hs,level,mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg (α:=ℝ) N)]
    · linarith
  change (∏ ℓ ∈ Q, (1+h ℓ)) ≤ 2*G at em
  change (A.card:ℝ)* (∏ ℓ ∈ Q, (1+h ℓ)) ≤ 6*N
  nlinarith only [small,mul_le_mul_of_nonneg_left em (Nat.cast_nonneg (α:=ℝ) A.card)]

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.variable_sieve
