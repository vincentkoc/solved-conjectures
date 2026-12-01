import Erdos478RecalibratedFiberTransforms
import Erdos478LogarithmicSampleBudgets

/-! The same sampled indices estimate a generating function at many
arguments by changing the rate inside the score. The label set includes empty fibers. -/
namespace Erdos478.MultiplicitySamples
open Finset BinomialReadout SampledRepeats
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def populationTransform (V : Finset α) (Y : Finset β) (f : α → β) (z : ℝ) :=
  ∑ y∈Y,z^(V.filter (fun i ↦ f i=y)).card

noncomputable def readTransform (Y : Finset β) (f : α → β) (r : ℝ) (k : ℕ) (J : Finset α) :=
  (Y.card:ℝ)-estimate r k f J

omit [DecidableEq α] in
theorem estimate_universe (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y)
    {J : Finset α} (sub : J⊆V) (r : ℝ) (k : ℕ) :
    estimate r k f J=∑ y∈Y,score r k (J.filter (fun i ↦ f i=y)).card := by
  apply sum_subset ((image_subset_image sub).trans covers)
  intro y _ missed
  have empty : J.filter (fun i ↦ f i=y)=∅ := filter_eq_empty_iff.mpr fun i hi eq ↦ missed (mem_image.mpr ⟨i,hi,eq⟩)
  rw [empty,card_empty,score_zero]

theorem weighted_estimate_at (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y) (s r : ℝ) (k : ℕ) :
    weighted V s (estimate r k f)=∑ y∈Y,trials s (V.filter (fun i ↦ f i=y)).card (score r k) := by
  rw [ThinnedImages.mask_congr V s (fun _ sub ↦ estimate_universe V Y f covers sub r k),ThinnedImages.mask_sum]
  exact sum_congr rfl fun y _ ↦ count_trials V s (fun i ↦ f i=y) _

theorem transform_bias (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y)
    {t r : ℝ} (lo : 0≤t) (hi : t≤1) (rp : 0<r) (ru : r≤1) (k : ℕ) :
    |weighted V (t*r) (readTransform Y f r k)-populationTransform V Y f (1-t)|≤(1-r)^(k+1)*V.card := by
  let b (y : β) := (V.filter (fun i ↦ f i=y)).card
  have total : (∑ y∈Y,(b y:ℝ))=V.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=V) (t:=Y) (f:=f) (fun i hi ↦ covers (mem_image_of_mem _ hi))).symm
  change |weighted V (t*r) (fun J ↦ (Y.card:ℝ)-estimate r k f J)-_|≤_
  rw [ThinnedImages.mask_sub,ThinnedImages.mask_const,weighted_estimate_at V Y f covers]
  have eq : (Y.card:ℝ)-(∑ y∈Y,trials (t*r) (b y) (score r k))-populationTransform V Y f (1-t)=
      -(∑ y∈Y,(trials (t*r) (b y) (score r k)-(1-(1-t)^(b y)))) := by
    rw [sum_sub_distrib,sum_sub_distrib]
    simp [populationTransform,b];ring
  rw [eq,abs_neg]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ y∈Y,(1-r)^(k+1)*b y := sum_le_sum fun y _ ↦ single_fiber_transform lo hi rp ru k (b y)
    _ = _ := by rw [←mul_sum,total]

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.populationTransform
#print axioms Erdos478.MultiplicitySamples.readTransform
#print axioms Erdos478.MultiplicitySamples.estimate_universe
#print axioms Erdos478.MultiplicitySamples.weighted_estimate_at
#print axioms Erdos478.MultiplicitySamples.transform_bias
