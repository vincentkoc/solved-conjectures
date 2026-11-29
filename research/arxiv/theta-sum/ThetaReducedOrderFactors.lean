import ThetaTwoOrderObstruction
import ThetaReducedPairCost

/-! When the common divisor is small, the large-order prime factors survive reduction to lowest terms. -/
namespace Arxiv.«2501.03234».ThetaReducedOrderFactors
open Filter Finset Real ThetaOrderSupport ThetaBoundedOrderPrimes ThetaRemainingNegativeRows
noncomputable section

theorem factor {p H j g : ℕ} (hp : p.Prime) (hj : j∈outside p (bad p H))
    (hg : g∣2*j+1) (hG : g≤H) :
    ∃ q∈((2*j+1)/g).primeFactors,∃ hc : p.Coprime q,H<orderOf (ZMod.unitOfCoprime p hc) := by
  have hj' := mem_range.mp (mem_filter.mp hj).1
  obtain ⟨q,hq,hc,hh⟩ := (outside_iff hp hj').mp hj
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqn := Nat.dvd_of_mem_primeFactors hq
  let : Fact q.Prime := ⟨hqp⟩
  have hcard : Fintype.card (ZMod q)ˣ≤q := by
    simpa using (Fintype.card_le_of_injective (fun x : (ZMod q)ˣ => (x:ZMod q)) Units.val_injective)
  have hgt := hh.trans_le (orderOf_le_card_univ.trans hcard)
  have hn : 0<2*j+1 := by omega
  have hg₀ : 0<g := Nat.pos_of_dvd_of_pos hg hn
  have hnot : ¬q∣g := Nat.not_dvd_of_pos_of_lt hg₀ (hG.trans_lt hgt)
  have hm := (Nat.div_mul_cancel hg)
  have hdvd : q∣(2*j+1)/g := (hqp.dvd_mul.mp (show q∣((2*j+1)/g)*g by rw [hm];exact hqn)).resolve_right hnot
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hqp,hdvd,(Nat.div_pos (Nat.le_of_dvd hn hg) hg₀).ne'⟩,hc,hh⟩

theorem pair {p j k U V : ℕ} (hp : p.Prime)
    (hj : j∈outside p (bad p U)) (hk : k∈outside p (bad p V))
    (hU : Nat.gcd (2*j+1) (2*k+1)≤U) (hV : Nat.gcd (2*j+1) (2*k+1)≤V) :
    let g := Nat.gcd (2*j+1) (2*k+1)
    ∃ q∈((2*j+1)/g).primeFactors,∃ r∈((2*k+1)/g).primeFactors, q≠r ∧
      ∃ hc : p.Coprime q,∃ hd : p.Coprime r,
        U<orderOf (ZMod.unitOfCoprime p hc) ∧ V<orderOf (ZMod.unitOfCoprime p hd) := by
  let g := Nat.gcd (2*j+1) (2*k+1)
  obtain ⟨q,hq,hc,h₁⟩ := factor hp hj (Nat.gcd_dvd_left ..) hU
  obtain ⟨r,hr,hd,h₂⟩ := factor hp hk (Nat.gcd_dvd_right ..) hV
  refine ⟨q,hq,r,hr,?_,hc,hd,h₁,h₂⟩
  rintro rfl
  have hpq := Nat.prime_of_mem_primeFactors hq
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hpq,Nat.dvd_of_mem_primeFactors hq,
    Nat.dvd_of_mem_primeFactors hr⟩) hcop

#print axioms factor
#print axioms pair
end
end Arxiv.«2501.03234».ThetaReducedOrderFactors
