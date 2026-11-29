import Erdos722LocalLatinSubgroupCensus
import Erdos722PlaneBlockDetectors
import Erdos722CertifiedPointGroupSpectrum

/-! # Sixty distinct attainable index-four subgroups detected by each base quadruple -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def detectors := localRealized.filter fun p => independentAxes p.1 p.2=true
theorem detector_number : detectors.card=60 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 16000000 in
  decide +kernel

set_option maxRecDepth 20000
attribute [local irreducible] localPlanes

theorem detector_spec {p : CharCode×CharCode} (hp : p∈detectors) :
    p∈localPlanes ∧ Function.Surjective (matrix p.1 p.2) ∧ LocalCut (matrix p.1 p.2) ∧ DetectsBlock (matrix p.1 p.2) := by
  obtain ⟨hr,test⟩ := mem_filter.mp hp
  obtain ⟨pl,a⟩ := mem_filter.mp hr
  exact ⟨pl,ordered_onto ((mem_localPlanes _).mp pl),(allowed_iff ..).mp a,(axes_iff ..).mp test⟩

def localPoints (g : Gauge d) (B : Block d) (m : CharCode×CharCode) :=
  jointCut g ((matrix m.1 m.2).comp (restriction B))

theorem localPoints_eq_iff (g : Gauge d) (B : Block d) {p q : CharCode×CharCode}
    (hp : p∈localPlanes) (hq : q∈localPlanes) : localPoints g B p=localPoints g B q ↔ p=q := by
  refine ⟨fun eq => ?_,fun eq => eq ▸ rfl⟩
  apply distinct_local_kernels hp hq
  apply SetLike.ext
  intro w
  obtain ⟨x,rfl⟩ := restriction_onto B w
  exact equal_kernel g eq x

def detectedFamily (g : Gauge d) := ((univ : Finset (Block d)) ×ˢ detectors).image fun p => localPoints g p.1 p.2

theorem detected_count (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    (detectedFamily g).card=60*Fintype.card (Block d) ∧ detectedFamily g⊆reached hd (cosets g u) := by
  let D := ((univ : Finset (Block d)) ×ˢ detectors)
  let f (p : Block d × (CharCode×CharCode)) := localPoints g p.1 p.2
  have inj : Set.InjOn f D := by
    rintro ⟨B,p⟩ bp ⟨C,q⟩ cq eq
    have P := detector_spec (mem_product.mp bp).2
    have Q := detector_spec (mem_product.mp cq).2
    have same : B=C := detected_block_unique hd g P.2.2.2 Q.2.2.2 eq
    subst C
    exact Prod.ext rfl ((localPoints_eq_iff g B P.1 Q.1).mp eq)
  constructor
  · change (D.image f).card=_
    rw [card_image_of_injOn inj,card_product,card_univ,detector_number,Nat.mul_comm]
  · rintro K hk
    obtain ⟨⟨B,p⟩,mem,rfl⟩ := mem_image.mp hk
    obtain ⟨_,onto,allowed,_⟩ := detector_spec (mem_product.mp mem).2
    apply (reachable_iff_certificate hd g u _ (onto.comp (restriction_onto B))).mpr
    exact Or.inl ⟨B,_,onto,allowed,fun _ => rfl⟩

#print axioms detector_number
#print axioms detected_count
end
end Erdos722.PlaneSpectrum
