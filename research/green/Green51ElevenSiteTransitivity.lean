import Green51ElevenConeStabilizer
import Green51FrameRows
import Green51GolayWitnesses

/-! # The affine stabilizer is transitive on the eighteen shortened Golay sites -/

open Finset Green50Downsets Green51GolayWitnesses Green51FrameRows Green51FrameMaps Green51FrameGrowth
open Green51SystematicChecks
namespace Green51ElevenCone
private def shortLabels : List ℕ := [0,1,2,4,8,16,32,64,128,256,512,1024,1393,1468,734,367,183,1938]
private def coneLabels : List ℕ := [0,1,2,4,8,16,32,64,128,256,512,1024,2048,2786,2936,1468,734,366,3876]
private def moves : List ℕ := [7468590107134805024,7360297003633820706,14386995487379309603,16791782579702903844,21197603663204890661,21129879490215189542,17738660965142447143,13059806192624309288,8721508891657421865,11003719101091035178,4833789810548652075,5099324313638870060,18998726642522863661,11939326873811784750,10563318760499158063,10887568828304606256,18856682080897768497,10643430374719722546]
private theorem all_moves : ∀ y∈shortLabels,∃ c∈moves,
    imageOK coneLabels coneLabels (matrix coneLabels c)=true ∧ (matrix coneLabels c).1=2*y := by
  decide +kernel

private theorem cone_labels : sites coneLabels=cone shortened := by decide +kernel
private theorem full_frame : frame⊆sites coneLabels := by decide +kernel

theorem transitive_seed {y : Base} (hy : y∈shortened) :
    ∃ g : Motion Base,shortened.image (act g)=shortened ∧ act g 0=y := by
  have setEq : shortened=(shortLabels.map (point 11)).toFinset := by decide +kernel
  rw [setEq] at hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have fresh : ∀ z∈shortLabels, embed (point 11 z)=point 12 (2*z) := by decide +kernel
  obtain ⟨c,_,ok,starts⟩ := all_moves v hv
  let m := matrix coneLabels c
  obtain ⟨u,t,image,law⟩ := certificate coneLabels coneLabels m.1 m.2 (of_decide_eq_true ok) full_frame
  rw [cone_labels] at image
  let a : Motion Ambient := (u,t)
  change (cone shortened).image (act a)=cone shortened at image
  have fa := fixed_apex sizes.2 no_affine a image
  have er := Finset.image_erase (f:=act a) (fun x y e => u.injective (add_right_cancel e)) (cone shortened) apex
  rw [image,fa] at er
  simp only [cone,erase_insert (Green51ElevenCone.fresh shortened)] at er
  obtain ⟨g,all⟩ := layer_motion (B:=shortened) (by decide +kernel) (by decide +kernel) a er
  have base : (shortened.image (act g)).map embed=(shortened.map embed).image (act a) := by
    simp only [map_eq_image,image_image,Function.comp_def,all]
  refine ⟨g,Finset.map_injective embed (base.trans er),?_⟩
  apply embed.injective
  rw [←all,fresh v hv]
  have first := law 0
  have pz : point 12 0=embed (0:Base) := by decide +kernel
  rw [pz] at first
  have w : applyWord m.1 m.2 0=m.1 := by
    have ww (c : Columns) : word c 0=0 := by induction c with
      | nil => rfl
      | cons p ps ih => simp [word,ih]
    simp [applyWord,ww]
  rw [w,starts] at first
  exact first

end Green51ElevenCone
#print axioms Green51ElevenCone.transitive_seed
