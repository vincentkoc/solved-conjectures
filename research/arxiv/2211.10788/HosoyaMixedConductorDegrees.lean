import HosoyaMixedRelationCounts
import HosoyaEvenConductorSquares
import HosoyaKummerDegreeIdentity
import HosoyaGoldenPhaseEmbedding

/-! Conductor corrections for unequal radical orders in the golden cyclotomic field. -/

namespace Arxiv.«2211.10788».HosoyaRadicalDegrees

open Polynomial Finset IsCyclotomicExtension HosoyaRadicalClasses
open scoped Classical
noncomputable section

theorem mixed_conductor_count {n i j : ℕ} (hi : 0 < i) (hj : 0 < j) (size : n=i*j)
    {E D : Type*} [Field E] [CharZero E] [Algebra ℚ E] [Algebra Golden E]
    [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    [FiniteDimensional Golden E] [IsAbelianGalois Golden E]
    [Field D] [CharZero D] [Algebra ℚ D] [IsCyclotomicExtension {5*n} ℚ D]
    (f : E →+* D) {z : E} (prim : IsPrimitiveRoot z n) :
    (univ.filter (fun p : Fin n × Fin i =>
      ∃ y : E, y^n=algebraMap Golden E (A^p.1.val*B^(j*p.2.val)))).card =
      (if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1) := by
  have hn : 0 < n := size ▸ Nat.mul_pos hi hj
  by_cases ev : Even n
  · obtain ⟨m,hm⟩ := ev
    have eq : n=2*m := by omega
    clear hm
    subst eq
    have mp : 0 < m := by omega
    have ev : Even (2*m) := ⟨m,by omega⟩
    rw [even_mixed_relation_count mp hi hj size prim]
    by_cases ie : Even i
    · simp only [ie,if_true,true_and,conductor_square_count hn ev f prim]
    · simp only [ie,if_false,false_and,mul_one,(conductor_square_classes hn ev f prim).1]
  · have odd : Odd n := Nat.not_even_iff_odd.mp ev
    have no4 : ¬4∣n := fun h => ev ((even_iff_two_dvd).mpr (dvd_trans (by decide : 2∣4) h))
    have ie : ¬Even i := fun h => ev (size ▸ h.mul_right j)
    rw [odd_mixed_relation_count odd hi hj size]
    simp [no4,ie]

/-- Exact relative degree over the golden phase at all positive mixed levels. -/
theorem mixed_relative_degree {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    let n := i*j
    let E := CyclotomicField n Golden
    let f := algebraMap Golden E
    let L := ((X^n-C (f A))*(X^i-C (f B))).SplittingField
    Module.finrank E L*((if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1)) = n*i := by
  let n := i*j
  let E := CyclotomicField n Golden
  let D := CyclotomicField (5*n) ℚ
  have hn : 0<n := Nat.mul_pos hi hj
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:Golden) := ⟨by exact_mod_cast hn.ne'⟩
  let : NeZero (5*n) := ⟨by positivity⟩
  let : IsCyclotomicExtension {n} Golden E := CyclotomicField.isCyclotomicExtension n Golden
  let : IsCyclotomicExtension {5*n} ℚ D := CyclotomicField.isCyclotomicExtension (5*n) ℚ
  let : FiniteDimensional Golden E := IsCyclotomicExtension.finiteDimensional {n} Golden E
  let : IsAbelianGalois Golden E := IsCyclotomicExtension.isAbelianGalois {n} Golden E
  let : FiniteDimensional ℚ E := Module.Finite.trans Golden E
  let : IsAbelianGalois ℚ D := IsCyclotomicExtension.isAbelianGalois {5*n} ℚ D
  obtain ⟨f⟩ := phase_embedding hn
  let : IsAbelianGalois ℚ E := IsAbelianGalois.of_algHom f
  obtain ⟨z,p⟩ := exists_isPrimitiveRoot Golden E (Set.mem_singleton n) hn.ne'
  obtain ⟨w,wa,wb,_,_⟩ := place_eleven
  let g := algebraMap Golden E
  have na : g A ≠ 0 := (_root_.map_ne_zero g).mpr fun h => wa (by rw [h,map_zero])
  have nb : g B ≠ 0 := (_root_.map_ne_zero g).mpr fun h => wb (by rw [h,map_zero])
  have count := mixed_conductor_count hi hj (show n=i*j from rfl) f.toRingHom p
  simp only [map_mul,map_pow] at count
  have deg := kummer_mixed_count hi hj (show n=i*j from rfl) p na nb
  change Module.finrank E _ * _ = n*i
  rw [←count]
  exact deg

end
end Arxiv.«2211.10788».HosoyaRadicalDegrees

#print axioms Arxiv.«2211.10788».HosoyaRadicalDegrees.mixed_conductor_count
#print axioms Arxiv.«2211.10788».HosoyaRadicalDegrees.mixed_relative_degree
