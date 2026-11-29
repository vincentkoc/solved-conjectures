import Green51SixteenExtensionMasks
import Green51AffineExtensionCounts

/-! # Computing and transporting the one-point deletion counts -/

open Finset Green50Downsets Green51SixteenSites Green51FourSpace Green51TenDimensions
open Green51FrameObstructions
open scoped Classical
namespace Green51OrbitPopulations
local notation "V" => Cube 11
local notation "F" => ZMod 2

noncomputable def older (A : Finset V) (d : ℕ) := A.filter (fun x => (extensions (A.erase x)).card=d)

def without (a : List ℕ) (x : ℕ) := a.filter (fun u => u != x)

theorem sites_without (a : List ℕ) (low : ∀v∈a,v<2^11) {x : ℕ} (hx : x∈a) :
    sites (without a x)=(sites a).erase (decode 11 x) := by
  have inj {u v : ℕ} (hu : u∈a) (hv : v∈a) (eq : decode 11 u=decode 11 v) : u=v :=
    (encode_decode (low _ hu)).symm.trans ((congrArg encode eq).trans (encode_decode (low _ hv)))
  ext y
  rw [entry,mem_erase,entry]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨ha,hne⟩ := List.mem_filter.mp hv
    exact ⟨fun eq => (bne_iff_ne.mp hne) (inj ha hx eq),v,ha,rfl⟩
  · rintro ⟨neq,v,hv,rfl⟩
    exact ⟨v,List.mem_filter.mpr ⟨hv,bne_iff_ne.mpr (fun eq => neq (congrArg (decode 11) eq))⟩,rfl⟩

theorem older_counts (a : List ℕ) (nd : (a.map (decode 11)).Nodup) (low : ∀v∈a,v<2^11)
    (size : 6≤(sites a).card) (safe : ¬∃p,FlatAt (sites a) p) (d : ℕ) :
    (older (sites a) d).card=(a.toFinset.filter (fun x => (available (without a x)).card=d)).card := by
  have each (x : ℕ) (hx : x∈a) : (extensions ((sites a).erase (decode 11 x))).card=
      (available (without a x)).card := by
    have sub : (without a x).Sublist a := List.filter_sublist
    have h := sites_without a low hx
    rw [←h];apply count_extensions _ ((sub.map _).nodup nd) (fun v hv => low v (sub.subset hv))
    · rw [h,card_erase_of_mem (entry.mpr ⟨x,hx,rfl⟩)];omega
    · rw [h];exact fun ⟨p,hp⟩ => safe ⟨p,Green51FlatSections.flat_mono (erase_subset _ _) hp⟩
  symm
  apply card_bij (fun x _ => decode 11 x)
  · intro x hx
    obtain ⟨ha,hd⟩ := mem_filter.mp hx
    have mem := List.mem_toFinset.mp ha
    exact mem_filter.mpr ⟨entry.mpr ⟨x,mem,rfl⟩,(each x mem).trans hd⟩
  · intro x hx y hy eq
    exact (encode_decode (low x (List.mem_toFinset.mp (mem_filter.mp hx).1))).symm.trans
      ((congrArg encode eq).trans (encode_decode (low y (List.mem_toFinset.mp (mem_filter.mp hy).1))))
  · intro y hy
    obtain ⟨mem,hd⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := entry.mp mem
    exact ⟨x,mem_filter.mpr ⟨List.mem_toFinset.mpr hx,(each x hx).symm.trans hd⟩,rfl⟩

theorem older_image (A : Finset V) (g : V ≃ₗ[F] V) (t : V) (d : ℕ) :
    (older A d).card=(older (A.image (fun y => g y+t)) d).card := by
  let f (x : V) := g x+t
  have inj : Function.Injective f := fun _ _ eq => g.injective (add_right_cancel eq)
  have key (x : V) : f x∈older (A.image f) d ↔ x∈older A d := by
    have mem : f x∈A.image f ↔ x∈A := by
      constructor
      · rintro hit;obtain ⟨y,hy,eq⟩ := mem_image.mp hit;exact inj eq ▸ hy
      · exact mem_image_of_mem f
    have deg : (extensions ((A.erase x).image f)).card=(extensions (A.erase x)).card :=
      (extension_count_image (A.erase x) g t).symm
    simp only [older,mem_filter,mem,←image_erase inj,deg]
  apply card_bij (fun x _ => f x)
  · intro x hx;exact (key x).mpr hx
  · intro _ _ _ _ eq;exact inj eq
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
    exact ⟨x,(key x).mp hy,rfl⟩

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.older_image
