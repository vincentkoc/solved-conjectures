import Erdos478UniformInformationMonotonicity

/-! # The conditional information of a finite sample partitioned by an observation -/
namespace Erdos478.WeightedInformation
open Finset Real SampleEntropy
noncomputable section
variable {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]

def part (I : Finset X) (s : X → Z) (z : Z) := I.filter fun x => s x=z

def conditionalTotal (I : Finset X) (s : X → Z) (f : X → Y) :=
  ∑ z∈I.image s,totalInfo (part I s z) f

def conditionalEntropy (I : Finset X) (s : X → Z) (f : X → Y) :=
  conditionalTotal I s f / I.card

theorem part_nonempty {I : Finset X} {s : X → Z} {z : Z} (hz : z∈I.image s) :
    (part I s z).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

theorem conditional_sum (I : Finset X) (s : X → Z) (f : X → Y) :
    conditionalTotal I s f = ∑ x∈I,information (part I s (s x)) f x := by
  unfold conditionalTotal totalInfo
  calc
    _ = ∑ z∈I.image s, ∑ x∈part I s z,information (part I s (s x)) f x :=
      sum_congr rfl fun z _ => sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2]
    _ = _ := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem s hx) _

theorem conditionalTotal_nonneg (I : Finset X) (s : X → Z) (f : X → Y) :
    0≤conditionalTotal I s f := sum_nonneg fun _ _ => totalInfo_nonneg _ _

theorem conditionalTotal_mono {J I : Finset X} (sub : J⊆I) (s : X → Z) (f : X → Y) :
    conditionalTotal J s f≤conditionalTotal I s f := by
  calc
    _ ≤ ∑ z∈J.image s,totalInfo (part I s z) f :=
      sum_le_sum fun _ _ => totalInfo_mono (filter_subset_filter _ sub) f
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_image sub) (fun _ _ _ => totalInfo_nonneg _ _)

def partLaw (I : Finset X) (hI : I.Nonempty) (s : X → Z) (z : Z) : Law X :=
  if hp : (part I s z).Nonempty then uniform _ hp else uniform I hI

theorem partLaw_eq {I : Finset X} (hI : I.Nonempty) {s : X → Z} {z : Z} (hz : z∈I.image s) :
    partLaw I hI s z=uniform _ (part_nonempty hz) := dif_pos (part_nonempty hz)

theorem conditional_as_mean (I : Finset X) (hI : I.Nonempty) (s : X → Z) (f : X → Y) :
    ((uniform I hI).imageLaw s).mean (fun z => (partLaw I hI s z).entropy f)=conditionalEntropy I s f := by
  change (∑ z∈I.image s,(uniform I hI).mass s z*(partLaw I hI s z).entropy f)=_
  unfold conditionalEntropy conditionalTotal
  rw [sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [partLaw_eq hI hz,uniform_entropy,uniform_mass]
  change ((part I s z).card:ℝ)/I.card*(_/(part I s z).card)=_
  have hp : (0:ℝ)<(part I s z).card := by exact_mod_cast card_pos.mpr (part_nonempty hz)
  field_simp

#print axioms conditionalTotal_mono
#print axioms conditional_as_mean
end
end Erdos478.WeightedInformation
