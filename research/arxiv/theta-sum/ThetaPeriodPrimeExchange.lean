import ThetaDisjointPrimeCofactors

/-! Exchanging large included primes for smaller omitted primes under a logarithmic period budget. -/
namespace Arxiv.«2501.03234».ThetaPeriodPrimeExchange
open Finset Filter Topology Real ThetaDisjointPrimeCofactors ThetaPrimeDivisibleMass
open ThetaPrimeAmplitudeLimit ThetaAllConductorEnergy ThetaPrimeMultipleTails ThetaConductorTailMeanTransfer
noncomputable section

def cost (s : Finset ℕ) := ∑ p∈s,log p
def weight (p : ℕ) := 1/(p:ℝ)^2

theorem divisors (s : Finset ℕ) {m : ℕ} (hm : 0 < m) (h : ∀ p∈s,p.Prime ∧ p∣m) : cost s ≤ log m := by
  have sub : s⊆m.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨(h p hp).1,(h p hp).2,hm.ne'⟩
  have d := (prod_dvd_prod_of_subset s m.primeFactors id sub).trans (Nat.prod_primeFactors_dvd m)
  have pos := prod_pos (fun p hp => (h p hp).1.pos)
  have H := log_le_log (Nat.cast_pos (α:=ℝ).mpr pos) (show (↑(∏ p∈s,p):ℝ) ≤ m by exact_mod_cast Nat.le_of_dvd hm d)
  simpa only [cost,Nat.cast_prod,log_prod (fun p hp => Nat.cast_ne_zero.mpr (h p hp).1.ne_zero)] using H

theorem compare {m Y : ℕ} (hm : 0 < m) (hy : 1<Y) (a b : Finset ℕ)
    (ha : ∀ p∈a,p.Prime ∧ p ≤ Y) (hb : ∀ p∈b,p.Prime ∧ Y<p) (hcost : log m ≤ cost a) :
    ∑ p∈b,weight p ≤ ∑ p∈(a∪b).filter (fun p => ¬p∣m),weight p := by
  classical
  let I := a.filter (fun p => p∣m)
  let O := a.filter (fun p => ¬p∣m)
  let B := b.filter (fun p => p∣m)
  let R := b.filter (fun p => ¬p∣m)
  have dis : Disjoint a b := disjoint_left.mpr fun p h v => (not_lt.mpr (ha p h).2) (hb p v).2
  have dis' : Disjoint I B := dis.mono (filter_subset ..) (filter_subset ..)
  have H := divisors (I∪B) hm (fun p hp => by
    rcases mem_union.mp hp with v|v
    · exact ⟨(ha p (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩
    · exact ⟨(hb p (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩)
  have e : cost I+cost O=cost a := sum_filter_add_sum_filter_not a _ _
  have z : cost (I∪B)=cost I+cost B := sum_union dis'
  have l := log_pos (Nat.one_lt_cast.mpr hy)
  have lo : B.card*log (Y:ℝ) ≤ cost B := by
    calc _ = ∑ _∈B,log (Y:ℝ) := by simp
         _ ≤ _ := sum_le_sum (fun p hp => log_le_log (by positivity) (by exact_mod_cast (hb p (mem_filter.mp hp).1).2.le))
  have hi : cost O ≤ O.card*log (Y:ℝ) := by
    calc _ ≤ ∑ _∈O,log (Y:ℝ) := sum_le_sum (fun p hp => log_le_log (Nat.cast_pos.mpr (ha p (mem_filter.mp hp).1).1.pos)
           (by exact_mod_cast (ha p (mem_filter.mp hp).1).2))
         _ = _ := by simp
  have ct : (B.card:ℝ) ≤ O.card := le_of_mul_le_mul_right (by linarith only [lo,hi,H,hcost,e,z]) l
  have rev {i j : ℕ} (pos : 0 < i) (v : i ≤ j) : weight j ≤ weight i := one_div_le_one_div_of_le
    (sq_pos_of_pos (Nat.cast_pos.mpr pos)) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast v) 2)
  have lW : (∑ p∈B,weight p) ≤ B.card*weight Y := by
    calc _ ≤ ∑ _∈B,weight Y := sum_le_sum (fun p hp => rev (by omega) (hb p (mem_filter.mp hp).1).2.le)
         _ = _ := by simp
  have uW : O.card*weight Y ≤ ∑ p∈O,weight p := by
    calc _ = ∑ _∈O,weight Y := by simp
         _ ≤ _ := sum_le_sum (fun p hp => rev (ha p (mem_filter.mp hp).1).1.pos (ha p (mem_filter.mp hp).1).2)
  have W := lW.trans ((mul_le_mul_of_nonneg_right ct (by dsimp [weight];positivity)).trans uW)
  have bsum : (∑ p∈B,weight p)+(∑ p∈R,weight p)=∑ p∈b,weight p := sum_filter_add_sum_filter_not b _ _
  have or : (a∪b).filter (fun p => ¬p∣m)=O∪R := filter_union ..
  rw [or,sum_union (dis.mono (filter_subset ..) (filter_subset ..)),←bsum]
  exact add_le_add_left W _

#print axioms divisors
#print axioms compare
end
end Arxiv.«2501.03234».ThetaPeriodPrimeExchange
