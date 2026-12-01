import DescartesSquarePrimeCode

/-! Counting the possible large primes at a fixed cofactor of a factor or its square root. -/

set_option pp.fullNames true

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma
namespace DescartesNumber.SpoofDensity

noncomputable def primeFiber (e u X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun p => p.Prime ∧ ¬p∣u ∧ Passes ((u*p)^e)

theorem mem_primeFiber {e u X p : ℕ} :
    p ∈ primeFiber e u X ↔ 1≤p ∧ p≤X ∧ p.Prime ∧ ¬p∣u ∧ Passes ((u*p)^e) := by
  classical
  simp only [primeFiber,mem_filter,mem_Icc,and_assoc]

theorem cofactor_fiber {e u : ℕ} (he : e=1 ∨ e=2) (up : 0<u) (X : ℕ) :
    (primeFiber e u X).card ≤ (σ 1 (u^e)).primeFactors.card+((2*u)^2).divisors.card := by
  classical
  let F := primeFiber e u X
  let T := σ 1 (u^e)
  let d := fun p => deficit ((u*p)^e)
  have tp : 0<T := sigma_pos 1 _ (pow_ne_zero _ up.ne')
  have vp : 0<(2*u)^2 := by positivity
  let E := F.filter fun p => ¬p∣T
  have good {p} (hp : p∈E) : p.Prime ∧ ¬p∣u ∧ Passes ((u*p)^e) ∧ ¬p∣T :=
    ⟨(mem_primeFiber.mp (mem_filter.mp hp).1).2.2.1,
      (mem_primeFiber.mp (mem_filter.mp hp).1).2.2.2.1,
      (mem_primeFiber.mp (mem_filter.mp hp).1).2.2.2.2,(mem_filter.mp hp).2⟩
  have codiv {p} (hp : p∈E) : d p ∣ (2*u)^2 := by
    obtain ⟨pp,pu,pass,nd⟩ := good hp
    rcases he with rfl|rfl
    · simp only [pow_one] at pass
      simp only [d,pow_one]
      exact ((large_prime_code pp up pu pass).resolve_left (by simpa [T] using nd)).1.trans
        (dvd_pow_self _ (by decide : 2≠0))
    · exact ((square_prime_code pp up pu pass).resolve_left nd).1.trans ⟨2,by ring⟩
  have unique : Set.InjOn d ↑E := by
    intro p hp q hq eq
    obtain ⟨pp,pu,pass,nd⟩ := good hp
    obtain ⟨qp,qu,qass,nq⟩ := good hq
    rcases he with rfl|rfl
    · simp only [pow_one] at pass qass
      have ip := (large_prime_code pp up pu pass).resolve_left (by simpa [T] using nd)
      have iq := (large_prime_code qp up qu qass).resolve_left (by simpa [T] using nq)
      have eq' : deficit (u*p)=deficit (u*q) := by simpa [d] using eq
      exact Nat.eq_of_mul_eq_mul_left ip.2.2 (ip.2.1.symm.trans (eq' ▸ iq.2.1))
    · have ip := (square_prime_code pp up pu pass).resolve_left nd
      have iq := (square_prime_code qp up qu qass).resolve_left nq
      obtain ⟨w,_,hw⟩ := pass
      have pos := (deficit_data (pow_pos (mul_pos up pp.pos) 2) hw).1
      exact quadratic_code_injective pos ip.2.1 (by simpa only [show deficit ((u*p)^2)=deficit ((u*q)^2) from eq] using iq.2.1)
  have ex : E.card ≤ ((2*u)^2).divisors.card :=
    card_le_card_of_injOn d (fun p hp => Nat.mem_divisors.mpr ⟨codiv hp,vp.ne'⟩) unique
  have inc : F.filter (fun p => p∣T) ⊆ T.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem_primeFiber.mp (mem_filter.mp hp).1).2.2.1,(mem_filter.mp hp).2,tp.ne'⟩
  have total := card_filter_add_card_filter_not (s:=F) (fun p => p∣T)
  change _+E.card=F.card at total
  exact total ▸ Nat.add_le_add (card_le_card inc) ex

theorem sigma_prime_count {u e : ℕ} (up : 0<u) :
    ((σ 1 (u^e)).primeFactors.card:ℝ)*Real.log 2 ≤ (2*e:ℕ)*Real.log u := by
  let T := σ 1 (u^e)
  have tp : 0<T := sigma_pos 1 _ (pow_ne_zero _ up.ne')
  have small : (∏ _p ∈ T.primeFactors,2) ≤ ∏ p ∈ T.primeFactors,p :=
    prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have le : 2^T.primeFactors.card ≤ (u^e)^2 := (by simpa using small : 2^T.primeFactors.card ≤ ∏ p ∈ T.primeFactors,p) |>.trans
    ((Nat.le_of_dvd tp T.prod_primeFactors_dvd).trans (sigma_le_pow_succ 1 _))
  have realLe : (2:ℝ)^T.primeFactors.card ≤ ((u:ℝ)^e)^2 := by exact_mod_cast le
  have logLe := Real.log_le_log (by positivity) realLe
  rw [Real.log_pow,Real.log_pow,Real.log_pow] at logLe
  push_cast
  convert logLe using 1
  ring

#print axioms DescartesNumber.SpoofDensity.mem_primeFiber
#print axioms DescartesNumber.SpoofDensity.cofactor_fiber
#print axioms DescartesNumber.SpoofDensity.sigma_prime_count
end DescartesNumber.SpoofDensity
