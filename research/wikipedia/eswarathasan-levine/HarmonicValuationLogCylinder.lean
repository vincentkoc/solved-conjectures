import HarmonicValuationPowers
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Logarithmic weights of harmonic valuation cylinders -/

open Filter Finset
open scoped Topology

namespace EswarathasanLevineConjecture.ValuationLevels

theorem interval_reciprocals {u v : ℕ} (hu : 0<u) (huv : u≤v) :
    ∑ n ∈ Finset.Ico u v, (n:ℝ)⁻¹ = (harmonic (v-1):ℝ)-(harmonic (u-1):ℝ) := by
  have range_sum (m : ℕ) (hm : 0 < m) :
      ∑ n ∈ Finset.range m, (n:ℝ)⁻¹ = (harmonic (m-1):ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    have h : Finset.Icc 1 (m-1)=(Finset.range m).erase 0 := by
      ext n; simp; omega
    rw [h]
    simpa using (Finset.sum_erase_add (Finset.range m) (fun n : ℕ => (n:ℝ)⁻¹) (Finset.mem_range.mpr hm)).symm
  have split := Finset.sum_Ico_eq_sub (fun n : ℕ => (n:ℝ)⁻¹) huv
  simpa only [range_sum v (hu.trans_le huv),range_sum u hu] using split

theorem logarithmic_cylinder {p a : ℕ} (hp : p.Prime) (ha : 0<a) :
    Tendsto (fun j : ℕ => ∑ n ∈ Finset.Ico (a*p^j) ((a+1)*p^j), (n:ℝ)⁻¹)
      atTop (𝓝 (Real.log (((a+1:ℕ):ℝ)/a))) := by
  have err (b : ℕ) (hb : 0<b) :
      Tendsto (fun j : ℕ => (harmonic (b*p^j-1):ℝ)-Real.log ((b:ℝ)*(p:ℝ)^j))
        atTop (𝓝 Real.eulerMascheroniConstant) := by
    have grow : Tendsto (fun j : ℕ => b*p^j) atTop atTop := by
      apply tendsto_atTop_mono (f:=fun j : ℕ => p^j)
      · intro j
        simpa using Nat.mul_le_mul_right (p^j) (show 1≤b from hb)
      · exact tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
    have minus : Tendsto (fun j : ℕ => b*p^j-1) atTop atTop :=
      (tendsto_sub_atTop_nat 1).comp grow
    apply (Real.tendsto_harmonic_sub_log_add_one.comp minus).congr
    intro j
    have pos : 0<b*p^j := Nat.mul_pos hb (pow_pos hp.pos _)
    have e : ((b*p^j-1:ℕ):ℝ)+1=(b:ℝ)*(p:ℝ)^j := by
      exact_mod_cast Nat.sub_add_cancel (show 1≤b*p^j from pos)
    change _-Real.log (((b*p^j-1:ℕ):ℝ)+1)=_
    rw [e]
  have pos : 0<(a:ℝ) := by exact_mod_cast ha
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have h := ((err (a+1) (by omega)).sub (err a ha)).const_add (Real.log (((a+1:ℕ):ℝ)/a))
  simp only [sub_self,add_zero] at h
  apply h.congr
  intro j
  have pos' : 0<a*p^j := Nat.mul_pos ha (pow_pos hp.pos _)
  rw [interval_reciprocals pos' (Nat.mul_le_mul_right _ (Nat.le_succ _))]
  have pa : (((a+1:ℕ):ℝ))≠0 := by exact_mod_cast Nat.succ_ne_zero a
  have pp' := (pow_pos pp j).ne'
  rw [Real.log_div pa pos.ne', Real.log_mul pa pp', Real.log_mul pos.ne' pp']
  abel

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.interval_reciprocals
#print axioms EswarathasanLevineConjecture.ValuationLevels.logarithmic_cylinder
