import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-! Equality in the fundamental identity forces all the primes over p to have norm p. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open NumberField Ideal Finset Module
open scoped NumberField
noncomputable section

def above (K : Type*) [Field K] [NumberField K] (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (span {(p:ℤ)}) (𝓞 K)

theorem full_prime_fibre {K : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
    (many : finrank ℚ K ≤ (above K p).card) :
    (above K p).card=finrank ℚ K ∧ ∀ P∈above K p,P.absNorm=p := by
  classical
  let b := span {(p:ℤ)}
  let : b.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have nz : b≠⊥ := by simp [b,hp.out.ne_zero]
  let S := above K p
  let w (P : Ideal (𝓞 K)) := b.ramificationIdx' P*b.inertiaDeg' P
  have pos (P : Ideal (𝓞 K)) (h : P∈S) : 0<b.ramificationIdx' P ∧ 0<b.inertiaDeg' P := by
    obtain ⟨hp',hover⟩ := (IsDedekindDomain.mem_primesOverFinset_iff nz _).mp h
    let : P.IsPrime := hp'
    let : P.LiesOver b := hover
    exact ⟨Nat.pos_iff_ne_zero.mpr (IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P nz),
      Ideal.inertiaDeg'_pos b P⟩
  have lo (P : Ideal (𝓞 K)) (h : P∈S) : 1≤w P := Nat.mul_pos (pos P h).1 (pos P h).2
  have fund : ∑ P∈S,w P=finrank ℚ K := Ideal.sum_ramification_inertia (𝓞 K) ℚ K nz
  have eq : S.card=finrank ℚ K := le_antisymm
    (by simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,fund] using sum_le_sum lo) many
  refine ⟨eq,?_⟩
  intro P hP
  change P∈S at hP
  have one : w P=1 := by
    by_contra ne
    have lt := sum_lt_sum lo ⟨P,hP,lt_of_le_of_ne (lo P hP) (Ne.symm ne)⟩
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,fund,eq,lt_self_iff_false] using lt
  have unit : b.inertiaDeg' P=1 := by
    have le := Nat.le_mul_of_pos_left (b.inertiaDeg' P) (pos P hP).1
    change _≤w P at le
    rw [one] at le
    exact le_antisymm le (pos P hP).2
  let : P.LiesOver b := ((IsDedekindDomain.mem_primesOverFinset_iff nz _).mp hP).2
  rw [Ideal.absNorm_eq_pow_inertiaDeg' P hp.out]
  change p^b.inertiaDeg' P=p
  rw [unit,pow_one]

#print axioms full_prime_fibre
end
end Arxiv.«2211.10788».CoindexDiscriminants
