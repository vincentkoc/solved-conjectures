import RunnerKernelMoments
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Primitive integer certificates for failures of the short-relation condition. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

def primitiveRow {k : ℕ} (b : Fin k → ℤ) : Prop :=
  ∃ z : Fin k → ℤ, ∑ i,z i*b i=1

theorem normalize_row {k : ℕ} (a : Fin k → ℤ) (hn : a≠0) :
    ∃ (d : ℤ) (b : Fin k → ℤ), d≠0 ∧ (∀ i, a i=d*b i) ∧ primitiveRow b := by
  classical
  let I := Ideal.span (Set.range a)
  let d := Submodule.IsPrincipal.generator I
  have dvd (i) : d∣a i := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp
    (Ideal.subset_span (Set.mem_range_self i))
  choose b hb using dvd
  have hd : d≠0 := by
    rintro hz
    apply hn
    funext i
    simp [hb i,hz]
  obtain ⟨z,hz⟩ := (Ideal.mem_span_range_iff_exists_fun (v:=a)).mp
    (Submodule.IsPrincipal.generator_mem I)
  refine ⟨d,b,hd,hb,z,mul_left_cancel₀ hd ?_⟩
  rw [mul_one,mul_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hz
  rw [hb i]
  ring

theorem short_primitive {k M : ℕ} (v : Fin k → ℤ) (hn : ¬separated v M) :
    ∃ b : Fin k → ℤ, primitiveRow b ∧ (∀ i,b i∈shortBox M) ∧ ∑ i,b i*v i=0 := by
  classical
  unfold separated at hn
  push Not at hn
  obtain ⟨a,ha,he,hn⟩ := hn
  obtain ⟨d,b,hd,hb,hp⟩ := normalize_row a hn
  refine ⟨b,hp,?_,mul_left_cancel₀ hd ?_⟩
  · intro i
    have hm := mem_Icc.mp (ha i)
    have h₁ : |a i|≤2*(M:ℤ) := abs_le.mpr hm
    have h₂ : 1≤|d| := Int.one_le_abs hd
    have h₃ := mul_le_mul_of_nonneg_right h₂ (abs_nonneg (b i))
    rw [hb i,abs_mul] at h₁
    exact mem_Icc.mpr (abs_le.mp (by simpa only [one_mul] using h₃.trans h₁))
  · rw [mul_zero,mul_sum,← he]
    apply sum_congr rfl
    intro i _
    rw [hb i,mul_assoc]

theorem primitive_nonzero {k : ℕ} {b : Fin k → ℤ} (hp : primitiveRow b) : b≠0 := by
  rintro rfl
  obtain ⟨z,h⟩ := hp
  simp at h

#print axioms LonelyRunnerConjecture.HalfScale.normalize_row
#print axioms LonelyRunnerConjecture.HalfScale.short_primitive

end LonelyRunnerConjecture.HalfScale
