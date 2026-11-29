import HosoyaEvenCyclotomicDegree
import Mathlib.Algebra.Algebra.Hom.Rat

/-! The golden cyclotomic phase embeds in the rational conductor 5n. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension HosoyaEvenRadicals HosoyaRadicalClasses
noncomputable section

theorem phase_embedding_of_golden {n : ℕ} (hn : 0<n)
    {D : Type*} [Field D] [CharZero D] [Algebra ℚ D] (ι : Golden →ₐ[ℚ] D)
    {w : D} (pw : IsPrimitiveRoot w n) : Nonempty (CyclotomicField n Golden →ₐ[ℚ] D) := by
  let E := CyclotomicField n Golden
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:Golden) := ⟨by exact_mod_cast hn.ne'⟩
  let : IsCyclotomicExtension {n} Golden E := CyclotomicField.isCyclotomicExtension n Golden
  let : Algebra Golden D := ι.toRingHom.toAlgebra
  let : IsSplittingField Golden E (X^n-1) := isSplittingField_X_pow_sub_one n Golden E
  have split : (((X^n-1:Golden[X]).map (algebraMap Golden D))).Splits := by
    rw [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,map_X]
    exact X_pow_sub_one_splits pw
  let f : E →ₐ[Golden] D := IsSplittingField.lift E (X^n-1:Golden[X]) split
  exact ⟨f.toRingHom.toRatAlgHom⟩

theorem phase_embedding {n : ℕ} (hn : 0<n) :
    Nonempty (CyclotomicField n Golden →ₐ[ℚ] CyclotomicField (5*n) ℚ) := by
  let D := CyclotomicField (5*n) ℚ
  have hd : 0<5*n := by omega
  let : NeZero (5*n) := ⟨hd.ne'⟩
  let : NeZero ((5*n:ℕ):ℚ) := ⟨by exact_mod_cast hd.ne'⟩
  let : IsCyclotomicExtension {5*n} ℚ D := CyclotomicField.isCyclotomicExtension (5*n) ℚ
  obtain ⟨z,pz⟩ := exists_isPrimitiveRoot ℚ D (Set.mem_singleton (5*n)) hd.ne'
  obtain ⟨ι⟩ := golden_embedding hd (dvd_mul_right 5 n) pz
  obtain ⟨w,pw⟩ := primitive_at_divisor hd (dvd_mul_left n 5) pz
  exact phase_embedding_of_golden hn ι pw

#print axioms phase_embedding
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
