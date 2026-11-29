import Green33SparseProfileEquality
import Green33SparsePartnerCounts

/-! A finite overlap threshold for a pair of signed count profiles. -/
namespace Green33SparseReflection
open Finset Green33TranslateOverlap
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def positiveSites (f:G→ℤ):Finset G:=univ.filter (fun z=>0<f z)

def candidateCenters (E F:G→ℤ):Finset G:=positiveSites E-positiveSites F

/-- If a factor is too large to meet pairs of different possible centers
at every label, the entire difference profile is a translate of the sum profile. -/
theorem sparse_translate (C:Finset G) (E F:G→ℤ) (non:∀ z,0≤E z)
    (energy:∑ z,F z^2=∑ z,E z^2) (assoc:∀ w,∑ x∈C,E (w+x)=∑ x∈C,F (w-x))
    (size:(candidateCenters E F).card.choose 2*maxDifference C<C.card) :
    ∃ t:G,∀ z,F (z-t)=E z := by
  obtain ⟨c,hc,t,partner⟩:=scarce_center C (candidateCenters E F) size
  refine ⟨t,one_center_profile C E F c t hc non energy assoc ?_⟩
  intro z hz x hx positive
  apply partner
  · exact mem_sub.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,z-c-x,mem_filter.mpr ⟨mem_univ _,positive⟩,by abel⟩
  simpa only [add_sub_cancel_left] using hx

#print axioms sparse_translate
end Green33SparseReflection
