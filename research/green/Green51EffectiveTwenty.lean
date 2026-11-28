import Green51FrameExhaustion
import Green51FrameIdentification

/-! # Unconditional affine classification of the twenty-point extremizers -/

open Finset Green50Downsets Green51TwentyCodeModels Green51TwentyOrbitClassification
open Green51TenDimensions Green51FrameIdentification Green51FrameRows Green51FrameExtension
open Green51FrameMaps Green51FrameCatalogue Green51FrameExhaustion
open scoped Classical Pointwise
namespace Green51EffectiveTwenty
local notation "F" => ZMod 2
local notation "V" => Cube 12
set_option Elab.async false

/-- The first model has an explicit affine three-space in its double. The
other twenty-one have certified affine identifications with the published
presentations. -/
private theorem final_case (i : Fin 22) :
    let A := sites (labels ((models 7).getD i.val []))
    (∃ p,FlatAt A p) ∨ ∃ k : Fin 21,SameOrbit A (labelSet k) := by
  fin_cases i
  · exact Or.inl omitted
  · exact Or.inr ⟨0,identifies _ _ 0xb49e4520833635cf (by decide +kernel)⟩
  · exact Or.inr ⟨20,identifies _ _ 0xa2a2098c8e378a6e (by decide +kernel)⟩
  · exact Or.inr ⟨16,identifies _ _ 0xc9889243a0679549 (by decide +kernel)⟩
  · exact Or.inr ⟨18,identifies _ _ 0x84c493341c703c6b (by decide +kernel)⟩
  · exact Or.inr ⟨15,identifies _ _ 0x369d249ba0850965 (by decide +kernel)⟩
  · exact Or.inr ⟨17,identifies _ _ 0xc9396940c2522a70 (by decide +kernel)⟩
  · exact Or.inr ⟨13,identifies _ _ 0xc7a200335c508923 (by decide +kernel)⟩
  · exact Or.inr ⟨6,identifies _ _ 0x831e45206625aa09 (by decide +kernel)⟩
  · exact Or.inr ⟨19,identifies _ _ 0x9790ad405825c66a (by decide +kernel)⟩
  · exact Or.inr ⟨14,identifies _ _ 0xc740679290d7ae65 (by decide +kernel)⟩
  · exact Or.inr ⟨5,identifies _ _ 0x983cf144c4191464 (by decide +kernel)⟩
  · exact Or.inr ⟨4,identifies _ _ 0xb53cf14124510660 (by decide +kernel)⟩
  · exact Or.inr ⟨1,identifies _ _ 0xa5b0201149289d06 (by decide +kernel)⟩
  · exact Or.inr ⟨7,identifies _ _ 0xa5a4b22083341cd1 (by decide +kernel)⟩
  · exact Or.inr ⟨10,identifies _ _ 0xd71148886627ad90 (by decide +kernel)⟩
  · exact Or.inr ⟨3,identifies _ _ 0x941c922cc417358f (by decide +kernel)⟩
  · exact Or.inr ⟨2,identifies _ _ 0xa0926591dcd8a1ec (by decide +kernel)⟩
  · exact Or.inr ⟨12,identifies _ _ 0x885ae289489bce4 (by decide +kernel)⟩
  · exact Or.inr ⟨11,identifies _ _ 0x60808e6adf153209 (by decide +kernel)⟩
  · exact Or.inr ⟨8,identifies _ _ 0xa944875a5b09b8cf (by decide +kernel)⟩
  · exact Or.inr ⟨9,identifies _ _ 0xa90a6f6ace8041cc (by decide +kernel)⟩

private theorem reverse {A B : Finset V} (h : SameOrbit A B) : SameOrbit B A := by
  obtain ⟨g,t,rfl⟩ := h
  refine ⟨g.symm,-g.symm t,?_⟩
  simp [Finset.image_image,Function.comp_def,add_assoc]

/-- A twenty-point subset of the binary twelve-cube avoids affine three-spaces
in its double if and only if it belongs to exactly one of the nine indicated
affine orbits. -/
theorem classification (A : Finset V) (size : A.card=20) :
    (¬∃ p,FlatAt A p) ↔ ∃! k : ↥surviving,SameOrbit A (labelSet k.val) := by
  constructor
  · intro avoid
    obtain ⟨B,hB,eq⟩ := covers_all at20 A size avoid
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hB
    obtain ⟨i,hi,ea⟩ := List.getElem_of_mem ha
    have sz : (models 7).length=22 := by decide
    have m : (models 7).getD i []=a := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,ea]
    have v := final_case ⟨i,by omega⟩
    change (∃ p,FlatAt (sites (labels ((models 7).getD i []))) p) ∨
      ∃ k : Fin 21,SameOrbit (sites (labels ((models 7).getD i []))) (labelSet k) at v
    rw [m] at v
    rcases v with flat|⟨k,rel⟩
    · exact ((preserves_avoidance eq avoid) flat).elim
    · have orig := orbit_trans eq rel
      have ok := (avoids k).mp (preserves_avoidance orig avoid)
      refine ⟨⟨k,ok⟩,orig,?_⟩
      intro l hl
      exact Subtype.ext (orbit_index (orbit_trans (reverse hl) orig))
  · rintro ⟨k,h,_⟩
    exact preserves_avoidance (reverse h) ((avoids k.val).mpr k.property)

end Green51EffectiveTwenty
#print axioms Green51EffectiveTwenty.classification
