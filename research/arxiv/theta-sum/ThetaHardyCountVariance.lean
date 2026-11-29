import ThetaHardyCountMoment

/-! Finite-interval second moment for an unweighted signed hyperbola. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyCountVariance
open ThetaHardyLabelAbel ThetaHardyLabelMoment ThetaPeriodMeans ThetaRowCorrelations

lemma raw_onMod (d H : ℕ) : OnMod d (raw d H) := by
  intro n
  have hc : (n%d).Coprime d ↔ n.Coprime d := by
    rw [← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,ZMod.natCast_mod]
  simp only [raw,wave,hc,ThetaCotangentTriangle.reciprocalSign,ZMod.natCast_mod]

lemma raw_abs (d H n : ℕ) : |raw d H n|≤(H/d:ℕ) := by
  unfold raw
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_sum (s:=range (H/d)) (fun u _ => ThetaHardyWedgeCounts.wave_small n d (u+1))

theorem finite : ∃ C : ℝ,0≤C ∧ ∀ Q H X : ℕ,
    (∑ n∈range X,(unweighted Q H n)^2)≤(C*X+2*(Q:ℝ)^2)*H^2 := by
  obtain ⟨C,hC,est⟩ := ThetaHardyCountMoment.complete
  refine ⟨C,hC,?_⟩
  intro Q H X
  let P := Q.factorial*Q.factorial
  have hp : 0<P := Nat.mul_pos Q.factorial_pos Q.factorial_pos
  have fac (d) (hd : d∈Icc 2 Q) : d∣Q.factorial :=
    Nat.dvd_factorial (by have := (mem_Icc.mp hd).1; omega) (mem_Icc.mp hd).2
  have moment := est Q H P hp (fun d hd => (fac d hd).trans (Nat.dvd_mul_right ..))
  have endpoint := ThetaHardyPeriodEndpoint.square (Icc 2 Q) id (fun d => raw d H) (fun d => ((H/d:ℕ):ℝ)) hp
    (fun d hd => by have := (mem_Icc.mp hd).1; change 0<d; omega)
    (fun d hd e he => Nat.mul_dvd_mul (fac d hd) (fac e he))
    (fun d _ => raw_onMod d H) (fun d _ => raw_abs d H) X
  change (∑ n∈range X,(unweighted Q H n)^2)≤(X:ℝ)*mean P (fun n => (unweighted Q H n)^2)+
    2*(∑ d∈Icc 2 Q,(d:ℝ)*(H/d:ℕ))^2 at endpoint
  have size : (∑ d∈Icc 2 Q,(d:ℝ)*(H/d:ℕ))≤(Q:ℝ)*H := by
    have row (d : ℕ) : (d:ℝ)*(H/d:ℕ)≤H := by exact_mod_cast Nat.mul_div_le H d
    apply (sum_le_sum (s:=Icc 2 Q) (fun d _ => row d)).trans
    simp only [sum_const,nsmul_eq_mul]
    gcongr
    exact_mod_cast (show (Icc 2 Q).card≤Q by simp [Nat.card_Icc])
  apply endpoint.trans
  calc
    _ ≤ (X:ℝ)*(C*H^2)+2*((Q:ℝ)*H)^2 := by gcongr
    _ = _ := by ring

end Arxiv.«2501.03234».ThetaHardyCountVariance
#print axioms Arxiv.«2501.03234».ThetaHardyCountVariance.finite
