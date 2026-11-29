import HosoyaKummerDegreeIdentity
import HosoyaEvenSquareRelationCount

/-! Even radical degrees over arbitrary rational abelian phase fields. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial Finset HosoyaRadicalClasses
open scoped Classical
noncomputable section

theorem even_degree_times_squares {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [Algebra Golden E] [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0<m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) :
    Module.finrank E (pairPolynomial E (2*m)).SplittingField * squareCount E = (2*m)^2 := by
  let f := algebraMap Golden E
  obtain ⟨w,wa,wb,_,_⟩ := place_eleven
  have na : A≠0 := fun h => wa (by rw [h,map_zero])
  have nb : B≠0 := fun h => wb (by rw [h,map_zero])
  have h := kummer_pair_count (by omega : 0<2*m) prim
    ((_root_.map_ne_zero f).mpr na) ((_root_.map_ne_zero f).mpr nb)
  have s := num_even_relations hm prim
  simp only [map_mul,map_pow] at s
  rw [←s]
  exact h

theorem even_degree_via_quadratic {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [Algebra Golden E] [IsScalarTower ℚ Golden E] [FiniteDimensional ℚ E] [IsAbelianGalois ℚ E]
    {m : ℕ} (hm : 0<m) {ζ : E} (prim : IsPrimitiveRoot ζ (2*m)) :
    Module.finrank E (pairPolynomial E (2*m)).SplittingField =
      m^2*Module.finrank E (pairPolynomial E 2).SplittingField := by
  have two : IsPrimitiveRoot (-1:E) (2*1) := by simpa using (IsPrimitiveRoot.neg_one (R:=E) 0 (by decide))
  have lo := even_degree_times_squares (by decide : 0<1) two
  have hi := even_degree_times_squares hm prim
  norm_num at lo
  have pos : 0<squareCount E := by unfold squareCount;omega
  apply Nat.eq_of_mul_eq_mul_right pos
  nlinarith only [hi,congrArg (m^2*·) lo]

#print axioms even_degree_times_squares
#print axioms even_degree_via_quadratic
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
