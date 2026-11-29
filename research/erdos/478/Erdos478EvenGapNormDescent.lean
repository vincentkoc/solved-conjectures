import Erdos478QuadraticSquareClasses
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Square tests in odd-degree root fields and their quadratic extensions. -/
namespace Erdos478.EvenGapNorm
open Polynomial IntermediateField Module
noncomputable section

theorem irreducible_comp_square {F : Type*} [Field F] {f : F[X]} (hm : f.Monic)
    (hi : Irreducible f) (hn : ¬IsSquare ((-1:F)^f.natDegree*f.coeff 0)) :
    Irreducible (f.comp (X^2)) := by
  apply irreducible_comp hm (monic_X_pow 2) hi
  intro E _ _ x hx
  simp only [Polynomial.map_pow,map_X]
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro y hy
  have int : IsIntegral F x := minpoly.ne_zero_iff.mp (hx ▸ hi.ne_zero)
  have eq := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis int)
  rw [adjoin.powerBasis_gen,adjoin.powerBasis_dim,minpoly_gen,hx] at eq
  apply hn
  exact eq ▸ (IsSquare.map (Algebra.norm F) ⟨y,by simpa [pow_two] using hy.symm⟩)

theorem nonsquare_in_quadratic_tower {F k E : Type*} [Field F] [Field k] [Field E]
    [Algebra F k] [Algebra k E] [Algebra F E] [IsScalarTower F k E] [CharZero k]
    [FiniteDimensional F k] [FiniteDimensional k E]
    {a b : F} {u : k} {z : E}
    (odd : Odd (finrank F k)) (two : finrank k E=2)
    (hu : Algebra.norm F u=a) (hz : z^2=algebraMap k E u)
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) (diff : ¬IsSquare (a/b)) :
    ¬IsSquare (algebraMap F E b) := by
  rintro ⟨y,hy⟩
  have hn (x : k) (e : x^2=u) : False := by
    apply ha
    rw [←hu,← e,map_pow,pow_two]
    exact ⟨_,rfl⟩
  have rem : y^2=algebraMap k E (algebraMap F k b) := by
    rw [←IsScalarTower.algebraMap_apply F k E,hy,pow_two]
  obtain ⟨x,hx⟩|⟨x,hx⟩ := SquareClasses.square_descent hn hz two rem
  · obtain ⟨i,hi⟩ := odd
    have h := congrArg (Algebra.norm F) hx
    rw [map_pow,Algebra.norm_algebraMap,hi] at h
    have bn : b≠0 := by rintro rfl; exact hb ⟨0,by simp⟩
    apply hb
    refine ⟨Algebra.norm F x/b^i,?_⟩
    rw [←pow_two,div_pow,eq_div_iff (by positivity : (b^i)^2≠0)]
    rw [h,pow_add,pow_mul]
    ring
  · obtain ⟨i,hi⟩ := odd
    have h := congrArg (Algebra.norm F) hx
    rw [map_pow,map_mul,Algebra.norm_algebraMap,hu,hi] at h
    have bn : b≠0 := by rintro rfl; exact hb ⟨0,by simp⟩
    apply diff
    refine ⟨Algebra.norm F x/b^(i+1),?_⟩
    rw [←pow_two,div_pow,h]
    rw [pow_add,pow_mul]
    field_simp
    ring

#print axioms irreducible_comp_square
#print axioms nonsquare_in_quadratic_tower
end
end Erdos478.EvenGapNorm
