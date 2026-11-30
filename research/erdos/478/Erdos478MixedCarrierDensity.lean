import Erdos478MixedCarrierSurvival
import Erdos478GrowingDoublingBudgets

/-! Fixed mixed-erasure budgets hold at ordinary prime density one. -/
namespace Erdos478.MultiplicativeErasures
open Finset Filter Real Topology PrimeSpacing AffineEndpointSets ProgressionErasures DoublingErasures
  GapDensity HalfDeficitDensity RootMoments
open scoped Classical
noncomputable section

theorem prime_union_le (X : ℕ) (P Q : ℕ → Prop) :
    primeFraction X (fun p => P p ∨ Q p)≤primeFraction X P+primeFraction X Q := by
  unfold primeFraction
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have cover : (Nat.primesLE X).filter (fun p => P p ∨ Q p)⊆
      (Nat.primesLE X).filter P ∪ (Nat.primesLE X).filter Q := by
    intro x hx
    obtain ⟨mem,h|h⟩ := mem_filter.mp hx
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,h⟩)
  rw [←Nat.cast_add,Nat.cast_le]
  convert! (card_le_card cover).trans (card_union_le ..) using 3

theorem fixed_mixed_density (pit : DegreeOnePrimeIdealTheorem) (K m b D : ℕ) :
    Tendsto (fun X => primeFraction X (MixedSurvival K m b D)) atTop (𝓝 1) := by
  let s := capacity K m
  let d := wordDimension (2*K) m
  let A := countingAverage pit
  apply dense_of_two_exceptions pit
  intro ε ep
  have hp : 0<ε/2 := by positivity
  obtain ⟨T,sz,bands,rare⟩ := frequent_bands A (2*(D+mixedCapacity K m*b)) 0 ep
  let F := obstruction s (bandCap T)
  have sp : 0<s := by dsimp [s,capacity];positivity
  obtain ⟨δ,dp,_,thin⟩ := AffineEndpointSets.obstruction_quantile sp (obstruction_regular s (bandCap T)) hp
  let addBad := AffineEndpointSets.criticalEvent F δ
  let mulBad := fun p => ShortRelation d (bandCap T) p (wordRadius d p)
  refine ⟨fun p => ¬Active T p,fun p => addBad p ∨ mulBad p,?_,?_,?_⟩
  · filter_upwards [mixed_survival_of_active T bands (K:=K) (m:=m) (b:=b) (D:=D) sz.ge,
      coefficient_root_eventually_fits s dp] with p good fits pr failed
    by_contra! neither
    exact failed (good pr neither.1 (fun bad => neither.2.1 ⟨_,fits,bad⟩) neither.2.2)
  · filter_upwards [rare] with X small
    change A.avg X (primeEvent (fun p => ¬Active T p))<ε at small
    rwa [show A.avg X (primeEvent (fun p => ¬Active T p))=primeFraction X (fun p => ¬Active T p)
      from ordinary_event X _] at small
  · filter_upwards [thin,(short_relation_density_zero d (bandCap T)).eventually_lt_const hp]
      with X addSmall mulSmall
    have u := prime_union_le X addBad mulBad
    change primeFraction X addBad<ε/2 at addSmall
    change primeFraction X mulBad<ε/2 at mulSmall
    linarith only [u,addSmall,mulSmall]

#print axioms fixed_mixed_density
end
end Erdos478.MultiplicativeErasures
