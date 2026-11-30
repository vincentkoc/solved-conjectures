import Green51LocalDerivativeMass
import Green51WeightedOccupancyEstimate
import Green51PopularGraphDimensions

/-! # Transporting representation thresholds to projected local patterns -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51RectangularGraphFlats Green51PopularGraphDimensions
namespace Green51PolynomialPopularFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

noncomputable def popular_hits {n x m : ℕ} (e : Cube n≃+Cube x×Cube m) (U : Finset (Cube n)) (h : ℕ) :
    Finset (Cube x→Cube m) := univ.filter fun f => U⊆popular (sample e.toEquiv f) h

theorem weighted_transport {n x m : ℕ} (e : Cube n≃+Cube x×Cube m) (K H : Submodule F (Cube x))
    (c : (K×H)≃ₗ[F] Cube x) (add : ∀ (i : K) (h : H), c (i,h)=(i:Cube x)+(h:Cube x))
    (U : Finset (Cube n)) (h : ℕ) :
    let T := local_targets e H U
    (popular_hits e U h).card≤(heavy_blocks K (trials T) (h*T.card)).card := by
  classical
  letI : DecidableEq ↥K := fun a b => Classical.propDecidable (a=b)
  dsimp only
  let E := restrict_cube (Y:=Cube m) c.toEquiv
  let T := local_targets e H U
  have sub : (popular_hits e U h).map E.toEmbedding⊆heavy_blocks K (trials T) (h*T.card) := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hg
    exact mem_filter.mpr ⟨mem_univ _,total_required e K H c add f U h (mem_filter.mp hf).2⟩
  simpa only [card_map] using card_le_card sub

theorem weighted_probability {n x m : ℕ} (e : Cube n≃+Cube x×Cube m) (K H : Submodule F (Cube x))
    (c : (K×H)≃ₗ[F] Cube x) (add : ∀ (i : K) (h : H), c (i,h)=(i:Cube x)+(h:Cube x))
    (U : Finset (Cube n)) (h : ℕ) :
    let T := local_targets e H U
    fraction (popular_hits e U h)≤heavy_fraction K T (h*T.card) := by
  have size : Fintype.card (Cube x)=Fintype.card H*Fintype.card K := by
    simpa only [Fintype.card_prod,Nat.mul_comm] using (Fintype.card_congr c.toEquiv).symm
  dsimp only
  unfold fraction heavy_fraction
  rw [←pow_mul,←size]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast weighted_transport e K H c add U h

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.popular_hits
#print axioms Green51PolynomialPopularFlats.weighted_transport
#print axioms Green51PolynomialPopularFlats.weighted_probability
