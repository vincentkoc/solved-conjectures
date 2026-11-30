import HosoyaPrimePowerIndices
import HosoyaSplitCoindexEquivalence
import HosoyaCoindexForcedSplitting

/-! The torus exponent governing a decimated Fibonacci progression. -/
namespace Arxiv.«2211.10788».ProgressionDensities
open IndexDivisors DicksonDivisors HosoyaCoindexFibres HosoyaSplitDensity
noncomputable section

theorem step_rank {m : ℕ} [NeZero m] (d : ℕ) :
    fibonacciStepRank m d=fibonacciStepRank m 1/(fibonacciStepRank m 1).gcd d := by
  let z := fibonacciStepRank m 1
  let g := z.gcd d
  have gp : 0<g := Nat.gcd_pos_of_pos_left d (rank_properties m 1).1
  have ez : z/g*g=z := Nat.div_mul_cancel (Nat.gcd_dvd_left z d)
  have ed : d/g*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_right z d)
  have same (j : ℕ) : fibonacciStepRank m d∣j ↔ z∣d*j := by
    simpa [z] using (fibonacciStepRank_dvd_iff m d j).trans (by
      simpa only [one_mul] using (fibonacciStepRank_dvd_iff m 1 (d*j)).symm)
  have cancel (j : ℕ) : z∣d*j ↔ z/g∣d/g*j := by
    calc z∣d*j ↔ z/g*g∣(d/g*j)*g := by rw [ez,show d/g*j*g=(d/g*g)*j by ring,ed]
         _ ↔ _ := Nat.mul_dvd_mul_iff_right gp
  apply Nat.dvd_antisymm
  · exact (same _).mpr ((cancel _).mpr (dvd_mul_left ..))
  · have h := (cancel _).mp ((same _).mp (dvd_refl _))
    exact (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left h

theorem torus_size {p : ℕ} [Fact p.Prime] (big : 11<p) :
    groupSize p=(if p%5=2 ∨ p%5=3 then p+1 else p-1) := by
  by_cases sq : IsSquare (5:ZMod p)
  · have cls := (OddHosoyaAction.Inert.inert_classes big).not.mp (not_not.mpr sq)
    obtain ⟨L⟩ := exists_logs big sq
    have h := L.order_rank big
    rw [←Units.val_pow_eq_pow_val,orderOf_units,orderOf_pow,←orderOf_units,L.order] at h
    have dv := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (p-1) L.a)
    rw [h] at dv
    rw [groupSize,if_pos dv,if_neg cls]
  · rw [if_pos ((OddHosoyaAction.Inert.inert_classes big).mp sq),groupSize,
      if_neg (fun dv => sq (split_of_minus_rank big dv))]

theorem rank_times_coindex {p : ℕ} [Fact p.Prime] (big : 11<p) :
    coindex p*fibonacciStepRank p 1=groupSize p :=
  Nat.div_mul_cancel (coindex_torus_data (by omega) (by omega) (by omega)).1

theorem decimated_exponent {p : ℕ} [Fact p.Prime] (big : 11<p) (d : ℕ) :
    groupSize p/(groupSize p).gcd (coindex p*d)=fibonacciStepRank p d := by
  have pos := HosoyaGlobalRank.coindex_positive big
  rw [←rank_times_coindex big,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ pos]
  exact (step_rank d).symm

#print axioms step_rank
#print axioms torus_size
#print axioms rank_times_coindex
#print axioms decimated_exponent
end
end Arxiv.«2211.10788».ProgressionDensities
