import ThetaBlockedFactorLists
import ThetaFactorListMerge
import ThetaPairwiseConductorSplit

/-! Packing every available small conductor into a prescribed number of bounded residue coordinates. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaFixedOrderConductorPacking

def fits (r H q : ℕ) : Prop := ∃ u : List ℕ,u.length≤r ∧ (∀ d∈u,0<d ∧ d≤H) ∧ q∣u.toFinset.lcm id

theorem original {q r H : ℕ} (rpos : 0<r) (hpos : 0<H) (dvd : q∣Nat.lcmUpto H)
    (small : q^2≤H^(r+1)) : fits r H q := by
  classical
  have qpos := Nat.pos_of_dvd_of_pos dvd (Nat.lcmUpto_pos H)
  let f (p : ℕ) := p^q.factorization p
  let l := q.primeFactors.toList.map f
  have ok : ∀ d∈l,0<d ∧ d≤H := by
    intro d m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    have prime := Nat.prime_of_mem_primeFactors (mem_toList.mp mp)
    have le := (Nat.factorization_prime_le_iff_dvd qpos.ne' (Nat.lcmUpto_ne_zero _)).mpr dvd p prime
    rw [Nat.factorization_lcmUpto _ prime] at le
    exact ⟨pow_pos prime.pos _,(Nat.pow_le_pow_right prime.pos le).trans (Nat.pow_log_le_self p hpos.ne')⟩
  have total : l.prod=q := (q.primeFactors.prod_map_toList f).trans (Nat.prod_primeFactors_pow_factorization qpos.ne').symm
  obtain ⟨u,hu,eq,ou,refs⟩ := ThetaFactorListMerge.close H l ok
  refine ⟨u,?_,ou,?_⟩
  · by_contra! lt
    have big := ThetaBlockedFactorLists.bound H u hu (by omega)
    rw [eq,total] at big
    exact big.not_ge (small.trans (Nat.pow_le_pow_right hpos lt))
  · by_cases z : u.toFinset.lcm id=0
    · rw [z];exact dvd_zero _
    rw [←Nat.factorization_prime_le_iff_dvd qpos.ne' z]
    intro p prime
    by_cases div : p∣q
    · have m := Nat.mem_primeFactors.mpr ⟨prime,div,qpos.ne'⟩
      have mem : f p∈l := List.mem_map.mpr ⟨p,mem_toList.mpr m,rfl⟩
      obtain ⟨a,ma,da⟩ := refs _ mem
      exact (prime.pow_dvd_iff_le_factorization z).mp (da.trans (dvd_lcm (f:=id) (List.mem_toFinset.mpr ma)))
    · rw [Nat.factorization_eq_zero_of_not_dvd div];exact Nat.zero_le _

end Arxiv.«2501.03234».ThetaFixedOrderConductorPacking
#print axioms Arxiv.«2501.03234».ThetaFixedOrderConductorPacking.original
