import HarmonicValuationLogCylinder

/-! # Logarithmic weights on entire digit levels -/

open Filter Finset
open scoped Topology Classical

namespace EswarathasanLevineConjecture.ValuationLevels

noncomputable def tailWeight (p k N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if (k:ℤ)+1≤defect p n then (n:ℝ)⁻¹ else 0

theorem prefix_weight {p k a : ℕ} (hp : p.Prime) (lo : p^k≤a) (hi : a<p^(k+1)) (j : ℕ) :
    tailWeight p k ((a+1)*p^j)-tailWeight p k (a*p^j)=
      if a∈harmonicNumDivisibleSet p then
        ∑ n ∈ Finset.Ico (a*p^j) ((a+1)*p^j), (n:ℝ)⁻¹ else 0 := by
  unfold tailWeight
  rw [←Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right _ (Nat.le_succ a))]
  have eq {n : ℕ} (hn : n∈Finset.Ico (a*p^j) ((a+1)*p^j)) :
      ((k:ℤ)+1≤defect p n) ↔ a∈harmonicNumDivisibleSet p := by
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hn
    have d := pow_pos hp.pos j
    have l' : p^(k+j)≤n := by rw [pow_add]; exact (Nat.mul_le_mul_right _ lo).trans l
    have u' : n<p^(k+j+1) := by rw [show k+j+1=k+1+j by omega,pow_add]; exact u.trans_le (Nat.mul_le_mul_right _ hi)
    have div : n/p^j=a := le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul d).mpr u))
      ((Nat.le_div_iff_mul_le d).mpr l)
    simpa only [div] using leading_digits hp l' u'
  by_cases h : a∈harmonicNumDivisibleSet p
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro n hn
    rw [if_pos ((eq hn).mpr h)]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun n hn => if_neg (fun he => h ((eq hn).mp he))

noncomputable def logMass (p k : ℕ) : ℝ :=
  ∑ a ∈ prefixes p k, Real.log (((a+1:ℕ):ℝ)/a)

theorem scale_weight {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Tendsto (fun j : ℕ => tailWeight p k (p^(k+j+1))-tailWeight p k (p^(k+j)))
      atTop (𝓝 (logMass p k)) := by
  let digits := Finset.Ico (p^k) (p^(k+1))
  let f := fun (j a : ℕ) => tailWeight p k ((a+1)*p^j)-tailWeight p k (a*p^j)
  let m := fun a : ℕ => if a∈harmonicNumDivisibleSet p then Real.log (((a+1:ℕ):ℝ)/a) else 0
  have limit (a : ℕ) (ha : a∈digits) : Tendsto (fun j : ℕ => f j a) atTop (𝓝 (m a)) := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ha
    dsimp only [f,m]
    simp_rw [prefix_weight hp lo hi]
    by_cases h : a∈harmonicNumDivisibleSet p
    · simp only [if_pos h]
      exact logarithmic_cylinder hp ((pow_pos hp.pos k).trans_le lo)
    · simp only [if_neg h]
      exact tendsto_const_nhds
  have lim := tendsto_finsetSum digits limit
  have msum : ∑ a ∈ digits, m a=logMass p k := by
    simp only [m,digits,logMass,prefixes,Finset.sum_filter]
  rw [msum] at lim
  apply lim.congr
  intro j
  simp only [f,digits]
  rw [Finset.sum_Ico_sub (fun a => tailWeight p k (a*p^j))
    (Nat.pow_le_pow_right hp.pos (by omega : k≤k+1))]
  rw [←pow_add,←pow_add,show k+1+j=k+j+1 by omega]

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.prefix_weight
#print axioms EswarathasanLevineConjecture.ValuationLevels.scale_weight
