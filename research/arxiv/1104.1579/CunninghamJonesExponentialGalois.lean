import CunninghamJonesOrderingPullbacks

/-! Dèbes's unary specialization theorem applied to a Jones ordering resolvent. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial Filter MulAction JonesOrdering
noncomputable section

theorem integral_family_shape {n : ℕ} (hn : 1<n) :
    (monicJonesFamily n).Monic ∧ (monicJonesFamily n).natDegree=n := by
  let K := AlgebraicClosure ℚ
  have sh := normalized_pullback_shape (K:=K) hn (by decide : 0<1)
  have eq := monicFamily_as_cover (K:=K) n 1
  have mon := (first_coefficient_embedding (K:=K)).monic_map_iff.mpr
    (show (rationalFibre K 1 (monicJonesFamily n)).Monic by rw [eq];exact sh.1)
  refine ⟨mon,?_⟩
  rw [←mon.natDegree_map (coefficientCover K 1)]
  change (rationalFibre K 1 (monicJonesFamily n)).natDegree=n
  rw [eq]
  exact sh.2.2

/-- For a fixed degree, the same unary input gives the full rational Galois group for
every sufficiently large odd exponent. The integer prime-chain predicates do not enter the hypothesis. -/
theorem eventually_full_jones_galois (specialize : unarySpecialization) {n : ℕ} (hn : 1<n) :
    ∀ᶠ t : ℕ in atTop, Odd t →
      let f := (jonesSumPolynomial (jonesConstant t) n).map (Int.castRingHom ℚ)
      Function.Bijective (toPermHom f.Gal (f.rootSet f.SplittingField)) ∧
        Module.finrank ℚ f.SplittingField=n.factorial := by
  obtain ⟨M,_,_,dr,pb⟩ := ordering_pullback_certificate (K:=AlgebraicClosure ℚ) hn
  have order := specialize (orderingFamily n M) (dr ▸ Nat.factorial_pos _) pb
  have src := eventually_irreducible_of_unary_specialization specialize (show 0<n by omega)
  filter_upwards [order,src] with t good simple
  intro odd
  let f := (jonesSumPolynomial (jonesConstant t) n).map (Int.castRingHom ℚ)
  have eq : (monicJonesFamily n).map (evalRingHom ((2:ℚ)^t))=f := monicFamily_at_odd odd n
  have unit := (integral_family_shape hn).1
  have mon : f.Monic := eq ▸ unit.map _
  have deg : f.natDegree=n := eq ▸ (unit.natDegree_map _).trans (integral_family_shape hn).2
  have irr : Irreducible (resolvent n M f) := by
    simpa only [orderingFamily,resolvent_map,eq] using good
  have sep : f.Separable := (simple odd).separable
  have rank := (resolvent_test mon sep deg M irr.separable).mp irr
  exact ⟨symmetric_of_splitting_degree sep (rank.trans (congrArg Nat.factorial deg.symm)),rank⟩

#print axioms integral_family_shape
#print axioms eventually_full_jones_galois
end
end CunninghamChain.JonesMonodromy
