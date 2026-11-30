import Green53SpanningSyndromeRadius
import Green53PhysicalPairBlockers
import Green53UniformPairGeometry

/-! # Iterated column sums obstruct physical affine flats -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking Green53ThreeZeroHammingWindow
namespace Green53GrowingRadiusCodimension
open scoped Classical
local notation "F" => ZMod 2

def dense_alphabet {K n : ℕ} (b : Fin K→Frame n) (d s : ℕ) : Prop :=
  ∀ Q : Cube n→ₗ[F] Cube d,Function.Surjective Q →
    ∃ i,(s+1)*2^d<2^s*(column_alphabet Q (b i)).card

theorem iterated_blocking {K n R r d : ℕ} {b : Fin K→Frame n} (good : dense_alphabet b d (r+1))
    (enough : 2≤r) (rad : n+r<2*(R+1)) (c : Fin K→Cube n) (T : Finset (Cube n)) :
    blocks d (omitted b c R T) := by
  intro Q onto w
  obtain ⟨i,large⟩ := good Q onto
  obtain ⟨u,eqn⟩ := syndrome_word enough Q onto (b i) large (w-Q ((b i).symm 1))
  refine ⟨_,flip_omission b rad c T i u,?_⟩
  rw [map_add,map_add,eqn]; abel

theorem dimension_ceiling {K n R r d : ℕ} {b : Fin K→Frame n} (good : dense_alphabet b d (r+1))
    (enough : 2≤r) (rad : n+r<2*(R+1)) (len : d≤n) (c : Fin K→Cube n) (T : Finset (Cube n)) :
    radius_dimension b c R T≤n-(d+1) := by
  rw [radius_dimension,←omitted_complement]
  exact blocking_dimension len (iterated_blocking good enough rad c T)

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.dense_alphabet
#print axioms Green53GrowingRadiusCodimension.iterated_blocking
#print axioms Green53GrowingRadiusCodimension.dimension_ceiling
