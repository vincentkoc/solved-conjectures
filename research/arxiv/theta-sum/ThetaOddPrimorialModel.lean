import ThetaConductorUpperEnvelope

/-! Odd primorials realize the minimal local factor simultaneously at every included prime. -/
namespace Arxiv.«2501.03234».ThetaOddPrimorialModel
open Finset Filter Real ThetaOddConductorAsymptotic ThetaRamificationRatio
open ThetaRamifiedPopulationCorrection ThetaPrimeConductorProduct ThetaAllConductorEnergy
open ThetaConductorPowerLimits ThetaConductorFactorProduct ThetaPrimitiveConductorCount
noncomputable section

def level (s : Finset OddPrime) := ∏ t∈s,t.val
theorem odd (s : Finset OddPrime) : Odd (level s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [level]
  | insert t s ht ih =>
    rw [level,prod_insert ht]
    exact (t.property.1.odd_of_ne_two (by have := t.property.2;omega)).mul ih

theorem squarefree (s : Finset OddPrime) : Squarefree (level s) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ h => ?_) (fun i _ => i.property.1.squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes i.property.1 j.property.1).mpr (fun e => h (Subtype.ext e)))

theorem factors (s : Finset OddPrime) : divisors (level s)=s := by
  ext t
  rw [mem_divisors (odd s).pos.ne',level,t.property.1.prime.dvd_finsetProd_iff]
  exact ⟨fun ⟨j,hj,hd⟩ => (Subtype.ext ((Nat.prime_dvd_prime_iff_eq t.property.1 j.property.1).mp hd) : t=j) ▸ hj,
    fun h => ⟨t,h,dvd_rfl⟩⟩

theorem top : Tendsto level atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  obtain ⟨r,hr,hp⟩ := Nat.exists_infinite_primes (max n 3)
  let t : OddPrime := ⟨r,hp,(le_max_right ..).trans hr⟩
  filter_upwards [eventually_ge_atTop ({t} : Finset OddPrime)] with s hs
  have hm : t∈s := hs (mem_singleton_self _)
  exact ((le_max_left ..).trans hr).trans (Nat.le_of_dvd (odd s).pos ((mem_divisors (odd s).pos.ne' t).mp (by simpa only [factors] using hm)))

def minimum (t : OddPrime) := ratio t*factor t.val

theorem combined {q : ℕ} (ho : Odd q) :
    prediction q=constant*∏ t∈divisors q,ratio t*ThetaExactPrimitivePopulation.localFactor q t.val := by
  have H : (∏ t∈divisors q,ThetaExactPrimitivePopulation.localFactor q t.val)=correction q := by
    apply prod_subtype_of_mem
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne : p≠2 := by rintro rfl;exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨pr,by have := pr.two_le;omega⟩
  rw [prod_mul_distrib,H,prediction,adjustment,mul_assoc]

theorem realize (s : Finset OddPrime) : model (level s)=constant*∏ t∈s,minimum t := by
  rw [model,if_pos (odd s),combined (odd s),factors]
  congr 1;apply prod_congr rfl
  intro t ht
  have hd := (mem_divisors (odd s).pos.ne' t).mp (by simpa only [factors] using ht)
  simp [minimum,ThetaExactPrimitivePopulation.localFactor,Nat.factorization_eq_one_of_squarefree (squarefree s) t.property.1 hd]

#print axioms top
#print axioms combined
#print axioms realize
end
end Arxiv.«2501.03234».ThetaOddPrimorialModel
