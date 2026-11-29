import Erdos722PlaneKernelCertificates
import Erdos722SteinerIndexFourObstructions

/-! # An exact certificate spectrum in the full labelled Steiner point group -/
namespace Erdos722.PlaneSpectrum
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem point_trace (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    (L : Datum d →+ Fibre) :
    automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=jointCut g L ↔
    ∀ x,(∀ B,Period (gaugePull g B (b B)) (restriction B x)) ↔ L x=0 := by
  have trace (x : Datum d) : pointMap g x∈automorphisms (design d hd b) ↔
      ∀ B,Period (gaugePull g B (b B)) (restriction B x) :=
    (labelledShift_mem hd b (field g x)).trans (field_preserves hd g u b x)
  constructor
  · intro eq x
    have keep := (centre_points hd g u _).mpr ⟨x,rfl⟩
    have both : pointMap g x∈automorphisms (design d hd b) ↔ pointMap g x∈
        automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b) :=
      ⟨fun h => ⟨keep,h⟩,fun h => h.2⟩
    rw [←trace,both,eq,joint_mem]
  · intro cut
    ext p
    constructor
    · rintro ⟨hc,hb⟩
      obtain ⟨x,rfl⟩ := (centre_points hd g u _).mp hc
      exact (joint_mem g L x).mpr ((cut x).mp ((trace x).mp hb))
    · rintro ⟨x,h,rfl⟩
      exact ⟨(centre_points hd g u _).mpr ⟨x,rfl⟩,(trace x).mpr ((cut x).mpr h)⟩

theorem reachable_iff_certificate (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (L : Datum d →+ Fibre) (onto : Function.Surjective L) :
    jointCut g L∈reached hd (cosets g u) ↔ Certificate restriction L := by
  have idx : jointCut g L∈planeSet hd (cosets g u) := by
    rw [planes_as_parameters,all_planes_spec hd g u]
    exact ⟨joint_inside hd g u _,joint_index hd g u L onto⟩
  constructor
  · intro h
    obtain ⟨b,eq⟩ := (mem_filter.mp h).2
    exact necessary_certificate _ restriction_onto L onto _ ((point_trace hd g u b L).mp eq)
  · intro h
    obtain ⟨q,eq⟩ := sufficient_certificate restriction L h
    let b (B : Block d) := inGauge g B (q B)
    have pull (B : Block d) : gaugePull g B (b B)=q B := by
      exact Equiv.symm_apply_apply _ _
    exact mem_filter.mpr ⟨idx,b,(point_trace hd g u b L).mpr (fun x => by simpa only [pull] using eq x)⟩

def certified (d : ℕ) := (masks d).filter fun m => Certificate restriction (twoForms m)

theorem reached_eq (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    reached hd (cosets g u)=(certified d).image (fun m => jointCut g (twoForms m)) := by
  ext K
  constructor
  · intro h
    have a := (mem_filter.mp h).1
    rw [planes_as_parameters] at a
    obtain ⟨m,hm,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,(reachable_iff_certificate hd g u _ ((forms_onto _).mpr hm)).mp h⟩,rfl⟩
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hm,c⟩ := mem_filter.mp hm
    exact (reachable_iff_certificate hd g u _ ((forms_onto _).mpr hm)).mpr c

theorem exact_mask_count (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    6*(reached hd (cosets g u)).card=(certified d).card := by
  let A := reached hd (cosets g u)
  let f (m : Datum d × Datum d) := jointCut g (twoForms m)
  have maps (m) (hm : m∈certified d) : f m∈A := by
    change _∈reached hd (cosets g u)
    rw [reached_eq]
    exact mem_image_of_mem _ hm
  have six (K) (hk : K∈A) : ((certified d).filter (fun m => f m=K)).card=6 := by
    have full : K∈allPlanes g := by
      rw [←planes_as_parameters hd g u]
      exact (mem_filter.mp hk).1
    convert all_six g full using 1
    congr 1
    ext m
    simp only [certified,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
    rintro ⟨hm,eq⟩
    exact ⟨⟨hm,(reachable_iff_certificate hd g u _ ((forms_onto _).mpr hm)).mp (eq ▸ hk)⟩,eq⟩
  change 6*A.card=_
  rw [card_eq_sum_card_fiberwise maps]
  calc 6*A.card=∑ _K∈A,6 := by simp [Nat.mul_comm]
       _=_ := sum_congr rfl (fun K m => (six K m).symm)

#print axioms reachable_iff_certificate
#print axioms exact_mask_count
end
end Erdos722.PlaneSpectrum
