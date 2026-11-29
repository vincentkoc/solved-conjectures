import HosoyaPrimeImpostorDegree
import HosoyaNonmonicRootThreshold

/-! The monic endpoint of the leading-coefficient classification. -/
namespace Arxiv.«2211.10788».LeadingCoefficient
open Polynomial PrimeFibre RootObstruction CongruenceClosure
noncomputable section

theorem monic_root_of_local {P : ℤ[X]} (mon : P.Monic) (deg : P.natDegree ≤ 4)
    (h : localRoots P) : ∃ x : ℤ, P.eval x=0 := by
  by_cases small : P.natDegree ≤ 1
  · exact linear_root_of_local small h
  by_contra! missing
  obtain ⟨p,_,hp,bad⟩ := obstruction_prime_above mon (by omega) deg missing 1
  obtain ⟨x,d⟩ := h p hp.pos
  apply bad (x:ZMod p)
  rw [eval₂_at_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d

theorem monic_witness : quintic19.leadingCoeff=1 ∧ quintic19.natDegree=5 ∧
    PrimeIntersective quintic19 ∧ ∀ x : ℤ, quintic19.eval x≠0 := by
  have h := QuinticIndex.five_quintic_false_positive
  have tests : QuinticIndex.PrimeTests 19 2 1 1 := by
    intro m mp _ B
    obtain ⟨p,gt,pr,hit⟩ := h.1 m mp B
    refine ⟨p,gt,pr,?_⟩
    simpa only [ProgressionClosure.Hit,one_mul,lucas_fibonacci_sum_two,Nat.cast_ofNat] using
      Int.natCast_modEq_iff.mpr hit
  have adm := (QuinticIndex.five_tests_iff (a:=19) (by decide) (by decide : 0<1)).mp tests
  have primeRoots := (QuinticIndex.prime_roots_iff 19).mpr adm
  refine ⟨quintic19_monic_degree.1.leadingCoeff,quintic19_monic_degree.2,?_,?_⟩
  · apply (cofinal_prime_roots _).mpr
    intro m mp B
    obtain ⟨p,big,pr,dv⟩ := primeRoots m mp B
    exact ⟨p,big,pr,by simpa only [quintic19_eval] using dv⟩
  · intro x zero
    have eq := (quintic19_eval x).symm.trans zero
    exact h.2 x (by rw [eq];decide +kernel)

#print axioms monic_root_of_local
#print axioms monic_witness
end
end Arxiv.«2211.10788».LeadingCoefficient
