import BassTracePrimeObstruction

/-! Prime-characteristic cases and the remaining infinite-order condition in the catalog statement. -/

set_option pp.fullNames true

universe u
namespace Arxiv.«math.0703548».PrimeCycles

variable {R G n : Type*} [CommRing R] [IsDomain R] [Group G] [Fintype n]
variable {p : ℕ} [primeFact : Fact p.Prime] [characteristic : CharP R p]

theorem catalog_iff :
    (type_of% (@bass_conjecture_integral_domain R _ _ G _ n _)) ↔
    ∀ (A : Matrix n n (MonoidAlgebra R G)), A*A=A → ∀ g : G, ¬IsOfFinOrder g →
      (∃ d : ℕ, 0 < d ∧ d ≤ (rankVector A).support.card ∧ IsConj (g^(p^d)) g ∧
        (matrixHattoriStallingsTraceAt A g)^(p^d) = matrixHattoriStallingsTraceAt A g) →
      matrixHattoriStallingsTraceAt A g = 0 := by
  classical
  constructor
  · intro H A hA g inf _
    exact H A hA g (by simp [orderOf_eq_zero inf])
  · intro H A hA g bad
    by_cases fin : IsOfFinOrder g
    · exact finite_order_bass (p:=p) A hA g fin bad
    by_contra nz
    exact nz (H A hA g fin (original_cycle (p:=p) A hA g nz))

include primeFact characteristic in
theorem torsion_catalog (torsion : ∀ g : G, IsOfFinOrder g) :
    type_of% (@bass_conjecture_integral_domain R _ _ G _ n _) := by
  apply (catalog_iff (p:=p)).mpr
  intro A hA g inf
  exact (inf (torsion g)).elim

include primeFact characteristic in
theorem residual_p_catalog
    (detect : ∀ g : G, g ≠ 1 → ∃ (Q : Type u) (_ : Group Q),
      ∃ q : G →* Q, IsPGroup p Q ∧ q g ≠ 1) :
    type_of% (@bass_conjecture_integral_domain R _ _ G _ n _) := by
  classical
  apply (catalog_iff (p:=p)).mpr
  intro A hA g inf _
  have ne : g ≠ 1 := by rintro rfl;exact inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow _⟩)
  obtain ⟨Q,_,q,pgroup,separates⟩ := detect g ne
  exact p_group_image_vanish q pgroup A hA g separates

#print axioms Arxiv.«math.0703548».PrimeCycles.catalog_iff
#print axioms Arxiv.«math.0703548».PrimeCycles.torsion_catalog
#print axioms Arxiv.«math.0703548».PrimeCycles.residual_p_catalog
end Arxiv.«math.0703548».PrimeCycles
