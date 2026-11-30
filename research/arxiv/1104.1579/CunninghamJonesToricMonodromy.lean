import CunninghamJonesRationalParameterCover
import CunninghamJonesCompositumDegree
import CunninghamJonesGeometricGroup
import CunninghamJonesToricZeroFibre

/-! The rational covers of the Jones parameter retain the degree of the whole splitting field. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial IntermediateField
noncomputable section
variable {K : Type*} [Field K]

def coveredFibre (p : K[X]) (b c : K) (d : ℕ) : (RatFunc K)[X] :=
  p.map (algebraMap K (RatFunc K))-C (parameter (coverPolynomial b c d))

theorem map_generic_to_cover {p : K[X]} (hp : 0<p.natDegree) (b c : K) (hc : c≠0)
    {d : ℕ} (hd : 0<d) :
    (genericFibre p).map (coverHom p hp b c hc d hd).toRingHom=coveredFibre p b c d := by
  let h := coverHom p hp b c hc d hd
  simp only [genericFibre,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,
    AlgHom.comp_algebraMap,AlgHom.toRingHom_eq_coe, RingHom.coe_coe,coverHom_gen,coveredFibre]

theorem regular_power_cover_degree [IsAlgClosed K] [CharZero K] {p : K[X]} (hm : p.Monic)
    (hp : 0<p.natDegree) {b c : K} (sep : (p-C b).Separable) (hc : c≠0) {d : ℕ} (hd : 0<d) :
    Module.finrank (RatFunc K) (coveredFibre p b c d).SplittingField =
      Module.finrank (baseField p) (genericFibre p).SplittingField := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K d
  let h := coverHom p hp b c hc d hd
  let : Algebra (baseField p) (RatFunc K) := h.toRingHom.toAlgebra
  have : IsSplittingField (baseField p) (RatFunc K) (X^d-C (scaledParameter p b c)) :=
    rational_cover_splits_radical hp b c hc hd hζ
  rw [←map_generic_to_cover hp b c hc hd]
  exact radical_base_change_degree _ (genericFibre_shape hm hp).1.ne_zero _ hd
    (hζ.map_of_injective (algebraMap K (baseField p)).injective)
    (regular_radical_full_degree hm hp sep hc hd) (RatFunc K)

theorem jones_toric_splitting_degree [IsAlgClosed K] [CharZero K] {n d : ℕ} (hn : 1<n) (hd : 0<d) :
    Module.finrank (RatFunc K) (coveredFibre (geom K n) ((3:K)⁻¹) (-(3/2:K)) d).SplittingField =
      n.factorial := by
  have pos : 0<n := by omega
  rw [regular_power_cover_degree (geom_shape n).1 (by rw [(geom_shape n).2];exact pos)
    (zeroFibre_separable pos) (by norm_num : -(3/2:K)≠0) hd]
  exact (jones_geometric_symmetric hn).2

#print axioms map_generic_to_cover
#print axioms regular_power_cover_degree
#print axioms jones_toric_splitting_degree
end
end CunninghamChain.JonesMonodromy
