import AgrawalRepeatedRootDescent
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Extract the finite-logarithm coefficients in the cyclic group algebra. -/

open Finset
namespace AgrawalConjecture.HarmonicPeriods

abbrev Cyclic (p r : ℕ) := AddMonoidAlgebra (ZMod (p^2)) (ZMod r)

noncomputable def generator (p r : ℕ) : Cyclic p r := AddMonoidAlgebra.single 1 1

private theorem generator_pow (p r k : ℕ) :
    (generator p r)^k = AddMonoidAlgebra.single (k : ZMod r) (1 : ZMod (p^2)) := by
  simp [generator,AddMonoidAlgebra.single_pow]

theorem local_congruence {n r p : ℕ} [Fact p.Prime] (h : Passes n r) (hr : 0 < r)
    (cop : n.Coprime r) (repeatP : p^2 ∣ n) :
    (generator p r-1)^p = (generator p r)^p-1 := by
  let f : ZMod n →+* Cyclic p r :=
    AddMonoidAlgebra.singleZeroRingHom.comp (ZMod.castHom repeatP (ZMod (p^2)))
  apply repeated_at_root h hr cop ((dvd_pow_self p (by decide : 2 ≠ 0)).trans repeatP) f
  · rw [←Nat.cast_pow,AddMonoidAlgebra.natCast_def]
    simp
  · rw [generator_pow, ZMod.natCast_self]
    rfl

private def row (p r : ℕ) (j : ZMod r) : ℤ :=
  ∑ i ∈ range (p-1), if (i+1 : ℕ) = (j : ZMod r) then coefficient p (i+1) else 0

theorem harmonic_columns {n r p : ℕ} [Fact p.Prime] (odd : Odd p) (h : Passes n r)
    (hr : 0 < r) (cop : n.Coprime r) (repeatP : p^2 ∣ n) (j : ZMod r) :
    (∑ i ∈ range (p-1), if ((i+1 : ℕ) : ZMod r) = j then ((i+1 : ℕ) : ZMod p)⁻¹ else 0) = 0 := by
  classical
  have pass := local_congruence h hr cop repeatP
  rw [binomial_defect odd,add_eq_left] at pass
  rw [mul_sum] at pass
  have value := congrArg (fun f : Cyclic p r => f.coeff j) pass
  have term (i : ℕ) :
      ((p : Cyclic p r)*((coefficient p (i+1) : Cyclic p r)*(generator p r)^(i+1))).coeff j =
      if ((i+1 : ℕ) : ZMod r)=j then (p : ZMod (p^2))*(coefficient p (i+1) : ZMod (p^2)) else 0 := by
    rw [generator_pow,AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.natCast_def]
    by_cases eq : (i : ZMod r)+1=j <;> simp [eq]
  have sumZero : ((p : ℤ)*row p r j : ZMod (p^2))=0 := by
    simpa [row,mul_sum,mul_ite,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,term]
      using value
  have dvd : (p : ℤ)^2 ∣ (p : ℤ)*row p r j := by
    have src := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ)*row p r j) (p^2)).mp
      (by simpa using sumZero)
    obtain ⟨w,hw⟩ := src
    exact ⟨w,hw.trans (by norm_cast)⟩
  have pn : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [pow_two] at dvd
  have rowZero := (ZMod.intCast_zmod_eq_zero_iff_dvd (row p r j) p).2
    ((mul_dvd_mul_iff_left pn).mp dvd)
  push_cast [row] at rowZero
  convert rowZero using 1
  apply sum_congr rfl
  intro i hi
  rw [coefficient_residue odd (by omega) (by have := mem_range.mp hi; omega)]
  simp only [Nat.cast_add,Nat.cast_one]

#print axioms AgrawalConjecture.HarmonicPeriods.local_congruence
#print axioms AgrawalConjecture.HarmonicPeriods.harmonic_columns
end AgrawalConjecture.HarmonicPeriods
