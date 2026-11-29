import ThetaPeriodPrimeExchange
import ThetaLCMPredictionLimit

/-! Uniform lower bounds for every period by the exchange of omitted primes. -/
namespace Arxiv.«2501.03234».ThetaBudgetOmittedPrimes
open Finset Filter Topology Real ThetaDisjointPrimeCofactors ThetaPrimeDivisibleMass
open ThetaPeriodPrimeExchange ThetaPrimeMultipleTails ThetaPrimeAmplitudeLimit ThetaLCMPredictionLimit
open ThetaLogTailWindow ThetaNaturalPrimeMeans
noncomputable section

def small (T Y : ℕ) := (Nat.primesLE Y).filter (fun p => T ≤ p)
def largeTail (Y : ℕ) := total (atPrimes weight) (Y+1)

theorem unit_tail (hAP : ProgressionMangoldt) :
    Summable (atPrimes weight) ∧ Tendsto (fun Y => scale Y*largeTail Y) atTop (𝓝 1) := by
  have H : Tendsto (fun p : ℕ => (p:ℝ)^2*weight p) primes (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    rw [Filter.EventuallyEq,primes,eventually_inf_principal]
    exact Eventually.of_forall (fun p hp => by dsimp [weight];field_simp [Nat.cast_ne_zero.mpr hp.ne_zero])
  have n (p : ℕ) : 0 ≤ weight p := by unfold weight;positivity
  have S := transfer hAP n H
  refine ⟨S.1,remove_first (f:=atPrimes weight) ?_ S.1 1 ?_ S.2⟩
  · intro p;by_cases hp : p.Prime <;> simp [atPrimes,ThetaSelectedPrimeReciprocal.selected,hp,n]
  · intro p _;by_cases hp : p.Prime <;> simp [weight,atPrimes,ThetaSelectedPrimeReciprocal.selected,hp]

theorem uniform_lower (hAP : ProgressionMangoldt) {c : ℝ} (hc : 0 < c) (hD : c < constantSum) :
    ∃ T : ℕ, ∀ Y ≥ T, 1 < Y → ∀ m : ℕ, 0 < m → log m ≤ cost (small T Y) →
      c*largeTail Y ≤ missing m := by
  obtain ⟨D,hs⟩ := (section_limit.eventually_const_lt hD).exists
  have H := (fixed D).eventually_const_lt hs
  rw [primes,eventually_inf_principal,eventually_atTop] at H
  obtain ⟨U,hU⟩ := H
  let T := max U (D+1)
  refine ⟨T,?_⟩
  intro Y hY hy m hm hcost
  classical
  have comp (p : ℕ) (hp : p.Prime) (hT : T ≤ p) : c*weight p ≤ captured D p := by
    have q := (hU p ((le_max_left ..).trans hT) hp).le
    rw [weight,←div_eq_mul_one_div]
    exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hp.pos))).mpr (by linarith)
  have S := (ThetaLogTailWindow.summable (unit_tail hAP).1 (Y+1)).hasSum
  apply le_of_tendsto' (S.mul_left c)
  intro s
  let a := small T Y
  let b := s.filter (fun p => p.Prime ∧ Y < p)
  let o := (a∪b).filter (fun p => ¬p∣m)
  have A (p : ℕ) (hp : p∈a) : p.Prime ∧ p ≤ Y ∧ T ≤ p :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have B (p : ℕ) (hp : p∈b) := (mem_filter.mp hp).2
  have O (p : ℕ) (hp : p∈o) : p.Prime ∧ T ≤ p ∧ ¬p∣m := by
    obtain ⟨v,nd⟩ := mem_filter.mp hp
    rcases mem_union.mp v with h|h
    · exact ⟨(A p h).1,(A p h).2.2,nd⟩
    · exact ⟨(B p h).1,hY.trans (B p h).2.le,nd⟩
  have e : ∑ p∈s,cut (atPrimes weight) (Y+1) p = ∑ p∈b,weight p := by
    dsimp only [b];rw [sum_filter];apply sum_congr rfl;intro p _
    by_cases hp : p.Prime <;> by_cases h : Y < p <;> simp [cut,atPrimes,ThetaSelectedPrimeReciprocal.selected,hp,h]
  rw [←mul_sum]
  rw [e]
  calc c*∑ p∈b,weight p ≤ c*∑ p∈o,weight p := mul_le_mul_of_nonneg_left
         (ThetaPeriodPrimeExchange.compare hm hy a b (fun p hp => ⟨(A p hp).1,(A p hp).2.1⟩) B hcost) hc.le
       _ = ∑ p∈o,c*weight p := mul_sum ..
       _ ≤ ∑ p∈o,captured D p := sum_le_sum (fun p hp => comp p (O p hp).1 (O p hp).2.1)
       _ ≤ missing m := finite o (fun p hp => ⟨(O p hp).1,lt_of_lt_of_le (by dsimp [T];omega) (O p hp).2.1,(O p hp).2.2⟩)

#print axioms unit_tail
#print axioms uniform_lower
end
end Arxiv.«2501.03234».ThetaBudgetOmittedPrimes
