import CunninghamJonesUnitFinitePlaces
import CunninghamJonesUnitInterpolationNodes

/-! A degree-only bound for the number of places in the unit equations. -/
namespace CunninghamChain.JonesUnitEquations
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

def above (p : ℤ) := IsDedekindDomain.primesOverFinset (Ideal.span {p}) (𝓞 K)

theorem prime_place_bounds {p : ℤ} (pr : Prime p) :
    (above K p).card≤Module.finrank ℚ K ∧
    ∀ v : HeightOneSpectrum (𝓞 K), (p:𝓞 K)∈v.asIdeal → v.asIdeal∈above K p := by
  have nz : Ideal.span {p}≠⊥ := mt Ideal.span_singleton_eq_bot.mp pr.ne_zero
  have mx : (Ideal.span {p}).IsMaximal := ((Ideal.span_singleton_prime pr.ne_zero).mpr pr).isMaximal nz
  refine ⟨Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K nz,?_⟩
  intro v hv
  apply (IsDedekindDomain.mem_primesOverFinset_iff nz _).mpr
  refine ⟨v.isPrime,⟨mx.eq_of_le (v.isPrime.comap (algebraMap ℤ (𝓞 K))).ne_top ?_⟩⟩
  exact (Ideal.span_singleton_le_iff_mem _).mpr hv

theorem finite_places_bound :
    (finitePlaces K).Finite ∧ (finitePlaces K).ncard≤2*Module.finrank ℚ K := by
  have two:=prime_place_bounds K (p:=2) (by norm_num)
  have three:=prime_place_bounds K (p:=3) (by norm_num)
  let all:=above K 2 ∪ above K 3
  have hm : Set.MapsTo HeightOneSpectrum.asIdeal (finitePlaces K) (all : Set (Ideal (𝓞 K))) := by
    intro v hv
    change (6:𝓞 K)∈v.asIdeal at hv
    rw [show (6:𝓞 K)=2*3 by norm_num] at hv
    obtain h|h:=v.isPrime.mem_or_mem hv
    · exact Finset.mem_union_left _ (two.2 v (by simpa using h))
    · exact Finset.mem_union_right _ (three.2 v (by simpa using h))
  have hi : Set.InjOn HeightOneSpectrum.asIdeal (finitePlaces K) :=
    fun _ _ _ _ e=>HeightOneSpectrum.ext_iff.mpr e
  refine ⟨Set.Finite.of_injOn hm hi all.finite_toSet, (Set.ncard_le_ncard_of_injOn _ hm hi all.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Finset.card_union_le ..).trans (by linarith [two.1,three.1])

def placeCount := Fintype.card (InfinitePlace K)+(finitePlaces K).ncard

theorem place_count_le : placeCount K ≤ 3*Module.finrank ℚ K := by
  rw [placeCount,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  linarith [(finite_places_bound K).2,InfinitePlace.card_add_two_mul_card_eq_rank K]

theorem tower_degree_le {j : ℕ} (hj : 0<j) : Module.finrank ℚ (Tower j)≤j.factorial := by
  classical
  let p:=fibreQ j
  have : Fact ((p.map (algebraMap ℚ (Tower j))).Splits) := ⟨SplittingField.splits p⟩
  have h:=Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p (Tower j))
  rw [Gal.card_of_separable (fibre_irreducible j hj).separable] at h
  calc
    _ ≤ Nat.card (Equiv.Perm (Node j)) := h
    _ = j.factorial := by rw [Nat.card_eq_fintype_card,Fintype.card_perm,node_count hj]

#print axioms finite_places_bound
#print axioms place_count_le
#print axioms tower_degree_le
end
end CunninghamChain.JonesUnitEquations
