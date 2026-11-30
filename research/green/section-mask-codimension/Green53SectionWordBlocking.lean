import Green53SectionWordProbability
import Green53IteratedColumnCovers

/-! # Quotient word coverage and the largest affine coset in the sumset -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking Green53ThreeZeroHammingWindow
  Green53GrowingRadiusCodimension
namespace Green53SectionMaskCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem reachable_word {n d r : ℕ} (Q : Cube n→ₗ[F] Cube d) (g : Frame n) {w : Cube d}
    (reach : w∈r • column_alphabet Q g) :
    ∃ u : Fin r→Option (Fin n),Q (g.symm (∑ j,flip_word (u j)))=w := by
  classical
  obtain ⟨v,hv⟩ := mem_nsmul.mp reach
  choose u hu using fun j : Fin r => alphabet_lift Q g (v j).property
  refine ⟨u,?_⟩
  rw [map_sum,map_sum]
  simpa only [hu,List.sum_ofFn] using hv

theorem word_blocking {K n R s d : ℕ} {b : Fin K→Frame n} (good : word_coverage b d s)
    (rad : n+(s-1)<2*(R+1)) (c : Fin K→Cube n) (T : Finset (Cube n)) :
    blocks d (omitted b c R T) := by
  intro Q onto w
  obtain ⟨i,full⟩ := good Q onto
  obtain ⟨u,eqn⟩ := reachable_word Q (b i) (full (w-Q ((b i).symm 1)))
  refine ⟨_,flip_omission b rad c T i u,?_⟩
  rw [map_add,map_add,eqn]; abel

theorem word_dimension {K n R s d : ℕ} {b : Fin K→Frame n} (good : word_coverage b d s)
    (rad : n+(s-1)<2*(R+1)) (len : d≤n) (c : Fin K→Cube n) (T : Finset (Cube n)) :
    radius_dimension b c R T≤n-(d+1) := by
  rw [radius_dimension,←omitted_complement]
  exact blocking_dimension len (word_blocking good rad c T)

end Green53SectionMaskCodimension

#print axioms Green53SectionMaskCodimension.reachable_word
#print axioms Green53SectionMaskCodimension.word_blocking
#print axioms Green53SectionMaskCodimension.word_dimension
