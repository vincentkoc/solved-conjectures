import Green51SeventeenAffineExtensions
import Green51ElevenSiteTransitivity
import Green51ElevenExtremalMass

/-! # All seventeen-point avoiding sets are equivalent to a Golay deletion -/

open Finset Green50Downsets Green51TenDimensions Green51GolayWitnesses
open Green51ElevenCone
namespace Green51ElevenDeletions
local notation "F" => ZMod 2
local notation "V" => Cube 11

theorem one_deletion {A : Finset V} (size : A.card=17) (avoid : ¬∃p,FlatAt A p) :
    ∃ g : Motion V,(shortened.erase 0).image (act g)=A := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(good A).card by rw [twelve size avoid]; decide)
  obtain ⟨fresh,ext⟩ := (good_iff size x).mp hx
  obtain ⟨h,img⟩ := (Green51ElevenCone.classification (insert x A)).mp
    ⟨by rw [card_insert_of_notMem fresh,size],ext⟩
  obtain ⟨y,hy,atX⟩ := mem_image.mp (show x∈shortened.image (act h) by rw [img]; exact mem_insert_self x A)
  obtain ⟨f,stab,atY⟩ := transitive_seed hy
  let g : Motion V := (f.1.trans h.1,h.1 f.2+h.2)
  have action (z) : act g z=act h (act f z) := by simp [act,g,add_assoc]
  have whole : shortened.image (act g)=insert x A := by
    calc
      _=(shortened.image (act f)).image (act h) := by rw [image_image]; exact image_congr (fun z _ => action z)
      _=_ := by rw [stab,img]
  have e := Finset.image_erase (f:=act g) (fun a b eq => g.1.injective (add_right_cancel eq)) shortened 0
  rw [whole,action,atY,atX,erase_insert fresh] at e
  exact ⟨g,e⟩

end Green51ElevenDeletions
#print axioms Green51ElevenDeletions.one_deletion
