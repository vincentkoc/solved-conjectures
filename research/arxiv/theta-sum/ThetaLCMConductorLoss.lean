import ThetaSmallMissingPowerMass

/-! A one-sided comparison of the lcm prediction error with the sum of its large prime divisibility losses. -/
namespace Arxiv.«2501.03234».ThetaLCMConductorLoss
open Finset Filter Topology Real ThetaDisjointPrimeCofactors ThetaPrimeDivisibleMass ThetaPrimeMultipleTails
open ThetaLogTailWindow ThetaAllConductorEnergy ThetaConductorTailMeanTransfer ThetaMissingPrimePowers
noncomputable section

def required (Y p : ℕ) := if p ≤ Y then firstMissingPower Y p else p

theorem witness {q Y : ℕ} (hq : 0<q) (hd : ¬q∣Nat.lcmUpto Y) :
    ∃ p∈q.primeFactors,required Y p∣q := by
  by_contra! hh
  apply hd
  rw [←Nat.factorization_prime_le_iff_dvd hq.ne' (Nat.lcmUpto_ne_zero _)]
  intro p hp
  rw [Nat.factorization_lcmUpto Y hp]
  by_contra! e
  have d := (hp.pow_dvd_iff_le_factorization hq.ne').mpr (show p.log Y+1 ≤ q.factorization p from e)
  have v := (dvd_pow_self p (by omega : p.log Y+1≠0)).trans d
  have h := hh p (Nat.mem_primeFactors.mpr ⟨hp,v,hq.ne'⟩)
  by_cases a : p ≤ Y
  · exact h (by simpa [required,a,firstMissingPower] using d)
  · exact h (by simpa [required,a] using v)

theorem multiples {r : ℕ} (hr : 0<r) (s : Finset ℕ) (hs : ∀ q∈s,r∣q) :
    ∑ q∈s,energy q ≤ multipleMass r := by
  let f := fun q : ℕ => q/r
  have val (q) (h : q∈s) : f q*r=q := Nat.div_mul_cancel (hs q h)
  have inj : Set.InjOn f s := fun i hi j hj e => (val i hi).symm.trans ((congrArg (·*r) e).trans (val j hj))
  have H := (finite_mass hr).sum_le_tsum (s.image f) (fun q _ => energy_nonneg _)
  rw [sum_image inj] at H
  exact (le_of_eq (sum_congr rfl (fun q hq => congrArg energy (val q hq).symm))).trans H

theorem charge {Y : ℕ} (s : Finset ℕ) (hs : ∀ q∈s,0<q ∧ ¬q∣Nat.lcmUpto Y) :
    ∑ q∈s,energy q ≤ ∑ p∈s.biUnion Nat.primeFactors,multipleMass (required Y p) := by
  classical
  let P := s.biUnion Nat.primeFactors
  let f := fun p q => if required Y p∣q then energy q else 0
  have row (q) (hq : q∈s) : energy q ≤ ∑ p∈P,f p q := by
    obtain ⟨p,hp,d⟩ := witness (hs q hq).1 (hs q hq).2
    have H := single_le_sum (f:=fun p => f p q) (fun r _ => by dsimp [f];split <;> simp [energy_nonneg])
      (mem_biUnion.mpr ⟨q,hq,hp⟩ : p∈P)
    simpa [f,d] using H
  calc
    _ ≤ ∑ q∈s,∑ p∈P,f p q := sum_le_sum row
    _ = ∑ p∈P,∑ q∈s,f p q := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨q,_,d⟩ := mem_biUnion.mp hp
      have pos := (Nat.prime_of_mem_primeFactors d).pos
      have h : 0<required Y p := by unfold required firstMissingPower;split <;> positivity
      dsimp only [f];rw [←sum_filter]
      exact multiples h _ (fun a ha => (mem_filter.mp ha).2)

theorem upper (hAP : ThetaNaturalPrimeMeans.ProgressionMangoldt) :
    ∃ E : ℝ,0 ≤ E ∧ ∀ Y : ℕ,0<Y →
      missing (Nat.lcmUpto Y) ≤ total (atPrimes multipleMass) (Y+1)+E/(Y:ℝ)^(5/4:ℝ) := by
  classical
  obtain ⟨E,hE,H⟩ := ThetaSmallMissingPowerMass.budget
  refine ⟨E,hE,?_⟩
  intro Y hY
  apply le_of_tendsto' (lost_summable (Nat.lcmUpto Y)).hasSum
  intro v
  let s := v.filter (fun q => ¬q∣Nat.lcmUpto Y ∧ 0<q)
  have he : (∑ q∈v,lost (Nat.lcmUpto Y) q)=∑ q∈s,energy q := by
    rw [←sum_filter_add_sum_filter_not v (fun q => ¬q∣Nat.lcmUpto Y ∧ 0<q)]
    have z : (∑ q∈v.filter (fun q => ¬(¬q∣Nat.lcmUpto Y ∧ 0<q)),lost (Nat.lcmUpto Y) q)=0 := by
      apply sum_eq_zero
      intro q h
      by_cases d : q∣Nat.lcmUpto Y
      · simp [lost,d]
      · have h₀ : q=0 := by have := (mem_filter.mp h).2;omega
        simp [lost,d,h₀,energy]
    rw [z,add_zero]
    exact sum_congr rfl (fun q h => if_neg (mem_filter.mp h).2.1)
  rw [he]
  apply (charge s (fun q h => ⟨(mem_filter.mp h).2.2,(mem_filter.mp h).2.1⟩)).trans
  let P := s.biUnion Nat.primeFactors
  have prime p (h : p∈P) : p.Prime := by obtain ⟨_,_,hd⟩ := mem_biUnion.mp h;exact Nat.prime_of_mem_primeFactors hd
  let a := P.filter (fun p => p ≤ Y)
  let b := P.filter (fun p => ¬p ≤ Y)
  have L := H hY a (fun p hp => ⟨prime p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have U := (ThetaLogTailWindow.summable (ThetaPrimeMultipleTails.original hAP).1 (Y+1)).sum_le_tsum b (fun n _ => by
    unfold cut atPrimes ThetaSelectedPrimeReciprocal.selected
    split_ifs <;> first | exact le_rfl | exact tsum_nonneg (fun _ => energy_nonneg _))
  have eq : (∑ p∈b,cut (atPrimes multipleMass) (Y+1) p)=∑ p∈b,multipleMass p := by
    apply sum_congr rfl
    intro p hp
    have pr := prime p (mem_filter.mp hp).1
    have lt := (mem_filter.mp hp).2
    simp [cut,atPrimes,ThetaSelectedPrimeReciprocal.selected,pr,show Y+1 ≤ p by omega]
  rw [eq] at U
  change _ ≤ total (atPrimes multipleMass) (Y+1) at U
  change (∑ p∈P,multipleMass (required Y p)) ≤ _
  rw [←sum_filter_add_sum_filter_not P (fun p => p ≤ Y)]
  have A : (∑ p∈a,multipleMass (required Y p))=∑ p∈a,multipleMass (firstMissingPower Y p) :=
    sum_congr rfl (fun p hp => by rw [required,if_pos (mem_filter.mp hp).2])
  have B : (∑ p∈b,multipleMass (required Y p))=∑ p∈b,multipleMass p :=
    sum_congr rfl (fun p hp => by rw [required,if_neg (mem_filter.mp hp).2])
  change (∑ p∈a,multipleMass (required Y p))+(∑ p∈b,multipleMass (required Y p)) ≤ _
  linarith only [A,B,L,U]

#print axioms witness
#print axioms charge
#print axioms upper
end
end Arxiv.«2501.03234».ThetaLCMConductorLoss
