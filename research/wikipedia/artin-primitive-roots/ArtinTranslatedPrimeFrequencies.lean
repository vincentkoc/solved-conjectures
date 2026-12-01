import ArtinPrimeMeanLimit
import ArtinUniformExceptionFraction

/-! Concentration of the literal Artin prime set around the canonical Artin constant. -/

set_option pp.fullNames true

open Finset Filter Real
open scoped Topology
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

noncomputable def atypical (A : ℤ) (H X : ℕ) (ε : ℝ) : Finset ℕ := by
  classical
  exact (range H).filter (fun n : ℕ =>
    ε ≤ |(count X (A+(n:ℤ)):ℝ)/X.primeCounting - ArtinConstant|)

theorem count_original (X : ℕ) (a : ℤ) :
    count X a = ((Icc 1 X).filter (fun p => p ∈ S a)).card := by
  classical
  unfold count
  apply congrArg card
  ext p
  simp only [mem_filter,Nat.mem_primesLE,mem_Icc]
  constructor
  · rintro ⟨⟨px,pr⟩,h⟩
    exact ⟨⟨pr.one_le,px⟩,h⟩
  · rintro ⟨⟨_,px⟩,h⟩
    exact ⟨⟨px,h.1⟩,h⟩

theorem concentration_of_level (lev : Level) (A : ℕ → ℤ) (H : ℕ → ℕ)
    (hp : ∀ᶠ X in atTop, 0 < H X)
    (long : Tendsto (fun X : ℕ => (X:ℝ)*(Real.log X)^2/H X) atTop (𝓝 0))
    {ε : ℝ} (eps : 0 < ε) :
    Tendsto (fun X => ((atypical (A X) (H X) X ε).card:ℝ)/H X) atTop (𝓝 0) := by
  classical
  have half : 0 < ε/2 := by positivity
  refine squeeze_zero' (Eventually.of_forall (fun X => by positivity)) ?_
    (original_concentration A H hp long half)
  have close := Metric.tendsto_nhds.mp (mean_limit_of_level lev) (ε/2) half
  filter_upwards [close,Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with X hm hpi
  have pp : (0:ℝ)<X.primeCounting := by exact_mod_cast (show 0<X.primeCounting from hpi)
  rw [Real.dist_eq] at hm
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hr,far⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hr,?_⟩
  have tri := abs_sub_le ((count X (A X+n):ℝ)/X.primeCounting)
    (totalMean X/X.primeCounting) ArtinConstant
  rw [←sub_div,abs_div,abs_of_pos pp] at tri
  apply (le_div_iff₀ pp).mp
  linarith

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.count_original
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.concentration_of_level

end ArtinPrimitiveRootsConjecture.TranslatedVariance
