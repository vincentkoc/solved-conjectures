import Erdos478GaloisFixedMoments
import Mathlib.NumberTheory.NumberField.Basic

/-! Integral roots of monic split polynomials and their reduction, with multiplicities. -/
namespace Erdos478.ReducedProgressions
open NumberField Polynomial FrobeniusCounts
noncomputable section
variable {L : Type*} [Field L] {g : ℤ[X]}

theorem map_int_twice {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) :
    (g.map (Int.castRingHom R)).map i = g.map (Int.castRingHom S) := by
  rw [Polynomial.map_map, RingHom.ext_int (i.comp _) (Int.castRingHom S)]

theorem mem_field_roots [Algebra ℚ L] (x : L) :
    x ∈ (g.map (Int.castRingHom ℚ)).rootSet L ↔ x ∈ (g.map (Int.castRingHom L)).roots := by
  classical
  simp only [rootSet,Finset.mem_coe,Multiset.mem_toFinset,aroots_def,map_int_twice]

theorem integral_roots_map (hg : g.Monic) :
    (g.map (Int.castRingHom (𝓞 L))).roots.map (algebraMap (𝓞 L) L) =
      (g.map (Int.castRingHom L)).roots := by
  classical
  let i := algebraMap (𝓞 L) L
  have e := filter_roots_map_range_eq_map_roots (f := i)
    RingOfIntegers.coe_injective (g.map (Int.castRingHom (𝓞 L)))
  rw [map_int_twice] at e
  refine e.symm.trans (Multiset.filter_eq_self.mpr ?_)
  intro x hx
  change x ∈ (g.map (algebraMap ℤ L)).roots at hx
  rw [mem_roots (hg.map _).ne_zero,IsRoot,eval_map_algebraMap] at hx
  exact ⟨⟨x,⟨g,hg,hx⟩⟩,rfl⟩

/-- Every residue field sees the full multiset of reductions, including at
ramified primes. Separability of the reduction is used later for injectivity. -/
theorem reduced_roots_map (hg : g.Monic) (split : (g.map (Int.castRingHom L)).Splits)
    {R : Type*} [CommRing R] [IsDomain R] (i : 𝓞 L →+* R) :
    (g.map (Int.castRingHom (𝓞 L))).roots.map i = (g.map (Int.castRingHom R)).roots := by
  rw [← map_int_twice (g := g) i]
  apply (hg.map _).roots_map_of_card_eq_natDegree
  have h := congrArg Multiset.card (integral_roots_map (L := L) hg)
  simpa only [Multiset.card_map,← split.natDegree_eq_card_roots,
    hg.natDegree_map] using h

#print axioms map_int_twice
#print axioms mem_field_roots
#print axioms integral_roots_map
#print axioms reduced_roots_map
end
end Erdos478.ReducedProgressions
