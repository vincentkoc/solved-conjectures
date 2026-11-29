import Erdos478EvenGapRelativeIrreducibility
import Erdos478CoprimeRootMoments

/-! The mixed root moment of two even gaps with distinct norm squareclasses. -/
namespace Erdos478.EvenGapPolynomial
open Polynomial Filter Topology RootMoments RootPairs MeanDeficit IdealMertens SplittingDensity
open EvenGapRadicand
noncomputable section

theorem mean_of_relative (A : PrimeAverage) (f g : ℤ[X]) (hf : f.Monic) (hg : g.Monic)
    (hi : Irreducible (f.map (algebraMap ℤ ℚ)))
    (hr : Irreducible ((g.map (algebraMap ℤ ℚ)).map (AdjoinRoot.of (f.map (algebraMap ℤ ℚ))))) :
    Tendsto (fun X => A.avg X (RootMoments.roots f * RootMoments.roots g)) atTop (𝓝 1) := by
  obtain ⟨K,_,_,j,hj',rank⟩ := exists_full_order_of_relative f g hf hg hi hr
  obtain ⟨B,hB⟩ := order_maps_count K j hj' rank
  have he := A.finite_change (a := RootMoments.roots f * RootMoments.roots g) (b := fun p => (linearCount K p : ℝ)) B (by
    intro p hp hprime
    obtain h := hB p hp hprime
    change (Nat.card (solutions f (ZMod p)) : ℝ) * Nat.card (solutions g (ZMod p)) = _
    rw [← Nat.cast_mul,← Nat.card_prod,Nat.card_congr (equiv f g (ZMod p)),h])
  have hfield : Tendsto (fun X => A.avg X (fun p => (linearCount K p : ℝ))) atTop (𝓝 1) :=
    A.ideal_mean K
  simpa only [sub_add_cancel,zero_add] using he.add hfield

theorem even_pair_mean (A : PrimeAverage) {r s : ℕ} (hr : 5≤r) (hs : 5≤s)
    (ro : Odd r) (so : Odd s) (cop : s.Coprime (2*r)) (sep : radicand r≤2*s) :
    Tendsto (fun X => A.avg X (RootMoments.roots (gapPoly (2*r)) *
      RootMoments.roots (gapPoly (2*s)))) atTop (𝓝 1) := by
  have irr := fullGap_irreducible (show 0<r by omega)
  let : Fact (Irreducible (fullGap r)) := ⟨irr⟩
  exact mean_of_relative A _ _ (gap_degree (by omega)).monic (gap_degree (by omega)).monic irr
    (irreducible_over_gap hr hs ro so cop (distinct_squareclasses hr (by omega) sep))

#print axioms even_pair_mean
#print axioms mean_of_relative
end
end Erdos478.EvenGapPolynomial
