import HarmonicValuationCriterion

/-! # Limiting harmonic valuation tail frequencies at prime powers -/

open Filter
open scoped Topology

namespace EswarathasanLevineConjecture.ValuationLevels

theorem count_at_power {p : ℕ} (hp : p.Prime) (k j : ℕ) :
    (tailCount p k (p^(k+j)):ℝ)=(tailCount p k (p^k):ℝ)+
      (prefixes p k).card*((p:ℝ)^j-1)/(p-1) := by
  have h : (p:ℝ)-1≠0 := by
    have : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    linarith
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k+(j+1)=k+j+1 by omega,scale_count hp]
    push_cast
    rw [ih,pow_succ]
    field_simp [h]
    <;> ring

noncomputable def powerFrequency (p k : ℕ) : ℝ :=
  ((prefixes p k).card:ℝ)/(((p:ℝ)-1)*p^k)

theorem power_frequency {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Tendsto (fun j : ℕ => (tailCount p k (p^(k+j)):ℝ)/(p:ℝ)^(k+j))
      atTop (𝓝 (powerFrequency p k)) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have pp1 : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have hm : (p:ℝ)-1≠0 := by linarith
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr pp.le) (inv_lt_one_of_one_lt₀ pp1)
  let c : ℝ := (tailCount p k (p^k):ℝ)/(p:ℝ)^k-powerFrequency p k
  have h : Tendsto (fun j : ℕ => powerFrequency p k+c*((p:ℝ)⁻¹)^j) atTop (𝓝 (powerFrequency p k)) := by
    simpa using (he.const_mul c).const_add (powerFrequency p k)
  apply h.congr
  intro j
  rw [count_at_power hp,pow_add,inv_pow]
  dsimp [c,powerFrequency]
  field_simp [hm,pp.ne']
  ring

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.count_at_power
#print axioms EswarathasanLevineConjecture.ValuationLevels.power_frequency
