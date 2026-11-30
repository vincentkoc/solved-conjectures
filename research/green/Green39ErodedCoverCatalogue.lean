import Green39PrimeFewEnds
import Green39ErosionProbabilityGain
import Green39CyclicEndCatalogue

/-! # The probability of covering through one eroded thickening -/

open Finset Real Green39WeightedSubsetAverage Green39IndependentHitting Green39ProgressionErosion
open scoped Pointwise Classical

namespace Green39ErodedCoverCatalogue

variable {p : ℕ} [Fact p.Prime]

noncomputable def family (d : ZMod p) (k m r : ℕ) : Finset (Finset (ZMod p)) :=
  (Green39CyclicEndCatalogue.shapes d r).filter fun U =>
    U.card ≤ m ∧ ∃ T : Finset (ZMod p), T.Nonempty ∧ U=T+interval d k

theorem size {d : ZMod p} (nz : d≠0) (k m r : ℕ) :
    (family d k m r).card ≤ 2*p^(2*r) := by
  apply (card_filter_le ..).trans
  apply (Green39CyclicEndCatalogue.count nz r).trans
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow ..)

theorem member {d : ZMod p} {k m r : ℕ} {U : Finset (ZMod p)} (mem : U∈family d k m r)
    (nz : d≠0) (kp : 0 < k) (fit : 2*m ≤ p) {s q : ℝ} (sp : 0 < s) (qp : 0 < q) (sq : s+q=1)
    (cost : 1/2 ≤ s*((k-1:ℕ):ℝ)) (large : 192*log p ≤ (p:ℝ)*s*q^m) :
    avg s q univ (fun A : Finset (ZMod p) => mark (A+erosion U d k=univ)) ≤
      ((p:ℝ)^(2*r+4))⁻¹ := by
  obtain ⟨hs,sz,T,nt,rfl⟩ := mem_filter.mp mem
  have count := (mem_filter.mp hs).2
  change (ends (T+interval d k) d).card=r at count
  let E := erosion (T+interval d k) d k
  have endsLe : (ends E d).card ≤ r := (ends_erosion T d kp).trans_eq count
  have identity := card T d k
  rw [count] at identity
  have room : E.card+r*(k-1) ≤ m := identity.le.trans sz
  have safe : 2*E.card ≤ p := by omega
  have en : E.Nonempty := nt.mono (subset T d kp)
  have prob := Green39PrimeFewEnds.bound E en safe nz sp qp sq
  have pin : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have lp : 0 ≤ log p := log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have rar := Green39ErosionProbabilityGain.rate (p:=p) qp sp sq room cost
  have compare : ((2*r+4:ℕ):ℝ)*log p ≤ (p:ℝ)*s*q^E.card/(3*((ends E d).card+1)) := by
    apply le_trans _ (rar.trans ?_)
    · push_cast
      nlinarith only [mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ (r:ℝ)+1),mul_nonneg (Nat.cast_nonneg r) lp]
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr endsLe) le_rfl) (by norm_num)
  apply prob.trans
  calc
    _ ≤ exp (-(((2*r+4:ℕ):ℝ)*log p)) := exp_le_exp.mpr (by simpa only [neg_div,neg_mul] using neg_le_neg compare)
    _ = _ := by rw [exp_neg,exp_nat_mul,exp_log pin]

#print axioms size
#print axioms member

end Green39ErodedCoverCatalogue
