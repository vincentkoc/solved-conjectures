import ThetaBoundedOrderPrimes
import ThetaRemainingNegativeRows

/-! Read the two finite masks as actual multiplicative orders modulo prime factors. -/
namespace Arxiv.«2501.03234».ThetaOrderSupport
open Finset ThetaBoundedOrderPrimes ThetaRemainingNegativeRows
noncomputable section

theorem not_bad_iff {p q H : ℕ} (hp : 1<p) (hq : q.Prime) (hc : p.Coprime q) :
    q∉bad p H ↔ H<orderOf (ZMod.unitOfCoprime p hc) := by
  refine ⟨order_gt hp hq hc,?_⟩
  intro ho h
  obtain ⟨d,hd,hq'⟩ := mem_biUnion.mp h
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  have ht := Nat.one_lt_pow (by omega : d≠0) hp
  have hmod := ((Nat.modEq_iff_dvd' ht.le).mpr (Nat.dvd_of_mem_primeFactors hq')).symm
  have hpow : (ZMod.unitOfCoprime p hc)^d=1 := by
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Units.val_one,Nat.cast_pow,Nat.cast_one]
      using (ZMod.natCast_eq_natCast_iff ..).mpr hmod
  exact (ho.trans_le (Nat.le_of_dvd hd₁ (orderOf_dvd_of_pow_eq_one hpow))).not_ge hd₂

theorem outside_iff {p H j : ℕ} (hp : p.Prime) (hj : j<p/2) :
    j∈outside p (bad p H) ↔
      ∃ q∈(2*j+1).primeFactors,∃ hc : p.Coprime q,H<orderOf (ZMod.unitOfCoprime p hc) := by
  simp only [outside,mem_filter,mem_range,hj,true_and]
  constructor
  · intro h
    obtain ⟨q,hq,hq'⟩ := Finset.not_subset.mp h
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqu := Nat.le_of_dvd (by omega : 0<2*j+1) (Nat.dvd_of_mem_primeFactors hq)
    have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hqp.pos (by omega))
    exact ⟨q,hq,hc,order_gt hp.one_lt hqp hc hq'⟩
  · rintro ⟨q,hq,hc,ho⟩ h
    exact ((not_bad_iff hp.one_lt (Nat.prime_of_mem_primeFactors hq) hc).mpr ho) (h hq)

#print axioms not_bad_iff
#print axioms outside_iff
end
end Arxiv.«2501.03234».ThetaOrderSupport
