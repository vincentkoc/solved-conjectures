import Green87InvariantProbabilityIndependence

/-! The explicit limit witnesses existence for the pinned proportions.
Every positive-index limit is transcendental, and weak decrease suffices
for the original strict-decrease question. -/

namespace Green87InvariantLimitArithmetic

open Filter Topology Polynomial Green87InvariantProbabilityIndependence
  Green87PositiveHarmonicWitness Green87PrimePowerProbabilitySeparation

noncomputable def limitValue (k : ℕ) : ℝ :=
  1-aeval (argument k.factorial) (polynomial k.factorial k)

theorem converges (k : ℕ) : Tendsto (fun n => Green87.i n k) atTop (𝓝 (limitValue k)) := by
  have h := failure_limit (Nat.factorial_pos k) (fun i hi le => Nat.dvd_factorial hi le)
  have result := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  simpa [limitValue] using result

theorem transcendental {k : ℕ} (hk : 0 < k) : Transcendental ℚ (limitValue k) := by
  let L := k.factorial
  let x := argument L
  let P := successPoly L k
  have le : k ≤ L := Nat.self_le_factorial _
  have pos : 0 < P.natDegree := by
    have h := strict_degree hk le
    rw [success_degree le]
    omega
  have eq : aeval x P=limitValue k := by simp [x,P,L,successPoly,hk.ne',limitValue]
  rw [←eq,transcendental_iff]
  intro Q zero
  have both : aeval x (Q.comp P)=0 := by rwa [aeval_comp]
  have small := (transcendental_iff.mp (Green87TranscendentalPoissonBase.base (Nat.factorial_pos k))) (Q.comp P) both
  rcases comp_eq_zero_iff.mp small with ok|hb
  · exact ok
  · have deg := congrArg natDegree hb.2
    simp at deg
    omega

theorem strict_iff_weak (p : ℕ → ℝ)
    (limits : ∀ k, Tendsto (fun n => Green87.i n k) atTop (𝓝 (p k))) :
    StrictAnti p ↔ Antitone p :=
  ⟨StrictAnti.antitone,fun weak => weak.strictAnti_of_injective (injective p limits)⟩

theorem canonical_reduction :
    (∀ p : ℕ → ℝ, (∀ k, Tendsto (fun n => Green87.i n k) atTop (𝓝 (p k))) → StrictAnti p) ↔
      Antitone limitValue := by
  constructor
  · exact fun h => (h _ converges).antitone
  · intro weak p hp
    have eq : p=limitValue := funext fun k => tendsto_nhds_unique (hp k) (converges k)
    exact (strict_iff_weak _ hp).mpr (eq ▸ weak)

end Green87InvariantLimitArithmetic

#print axioms Green87InvariantLimitArithmetic.limitValue
#print axioms Green87InvariantLimitArithmetic.converges
#print axioms Green87InvariantLimitArithmetic.transcendental
#print axioms Green87InvariantLimitArithmetic.strict_iff_weak
#print axioms Green87InvariantLimitArithmetic.canonical_reduction
