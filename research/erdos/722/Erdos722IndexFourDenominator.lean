import Erdos722EveryPlaneQuotient
import Erdos722PlaneQuotientMasks

/-! # The complete index-four subgroup count in the labelled maximal point group -/
namespace Erdos722.IndexFourMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum IndexTwoMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def allPlanes (g : Gauge d) := (masks d).image fun m => jointCut g (twoForms m)

theorem all_planes_spec (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (K : Subgroup (Perm (Fin (4*2^d)))) : K∈allPlanes g ↔
      K≤automorphisms (design d hd (cosets g u)) ∧ K.relIndex (automorphisms (design d hd (cosets g u)))=4 := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    exact ⟨joint_inside hd g u _,joint_index hd g u _ ((forms_onto m).mpr hm)⟩
  · rintro ⟨sub,idx⟩
    obtain ⟨L,onto,rfl⟩ := present_index_four hd g u K sub idx
    exact mem_image.mpr ⟨encode L,(forms_onto _).mp (by rw [forms_encode];exact onto),by rw [forms_encode]⟩

theorem all_six (g : Gauge d) {K : Subgroup (Perm (Fin (4*2^d)))} (hk : K∈allPlanes g) :
    ((masks d).filter fun m => jointCut g (twoForms m)=K).card=6 := by
  have inject : Function.Injective (twoForms (d:=d)) := fun _ _ eq =>
    by simpa only [encode_forms] using congrArg encode eq
  have closed (i) (hi : i∈masks d) (s : Colour) : ∃ j∈masks d,twoForms j=(moveHom s).comp (twoForms i) := by
    let L := (moveHom s).comp (twoForms i)
    have onto : Function.Surjective L := (move_surjective s).comp ((forms_onto i).mpr hi)
    exact ⟨encode L,(forms_onto _).mp (by rw [forms_encode];exact onto),forms_encode L⟩
  exact six_presentations (masks d) twoForms inject (fun m hm => (forms_onto m).mpr hm) closed g hk

theorem all_planes_card (g : Gauge d) : 6*(allPlanes g).card=(4^(d+1)-1)*(4^(d+1)-2) := by
  rw [←masks_card]
  have eq := card_eq_sum_card_fiberwise (s:=masks d) (t:=allPlanes g) (f:=fun m => jointCut g (twoForms m))
    (fun m hm => mem_image_of_mem _ hm)
  rw [eq]
  simpa [mul_comm] using (sum_congr (s₁:=allPlanes g) rfl fun _ hk => (all_six g hk).symm)

#print axioms all_planes_spec
#print axioms all_planes_card
end
end Erdos722.IndexFourMotions
