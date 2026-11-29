import Green51MarkedIncidenceBalance
import Green51AvoiderDegreeLayers
import Green51DeletionExtensionMasks
import Green51FifteenCompletionNumbers

/-! # Incidence balances between successive degree layers -/

open Finset Green50Downsets Green51SixteenSites Green51CompletionNumbers Green51TenDimensions
open scoped Classical
namespace Green51OrbitPopulations
local notation "V" => Cube 11

theorem up_layer {A : Finset V} {n : ℕ} (size : A.card=n) (e : ℕ) :
    upwards A (layer (n+1) e)=children A e := by
  ext x
  constructor
  · intro hx
    obtain ⟨fresh,hit⟩ := (mem_filter.mp hx).2
    obtain ⟨⟨_,safe⟩,deg⟩ := in_layer.mp hit
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fresh,safe⟩,deg⟩
  · intro hx
    obtain ⟨ext,deg⟩ := mem_filter.mp hx
    obtain ⟨fresh,safe⟩ := (mem_filter.mp ext).2
    exact mem_filter.mpr ⟨mem_univ _,fresh,in_layer.mpr ⟨⟨by rw [card_insert_of_notMem fresh,size],safe⟩,deg⟩⟩

theorem down_layer {B : Finset V} {n : ℕ} (size : B.card=n+1) (safe : ¬∃p,FlatAt B p) (d : ℕ) :
    downwards B (layer n d)=older B d := by
  ext x
  simp only [downwards,older,mem_filter,in_layer]
  constructor
  · rintro ⟨hx,_,hd⟩;exact ⟨hx,hd⟩
  · rintro ⟨hx,hd⟩
    refine ⟨hx,⟨?_,fun ⟨p,hp⟩ => safe ⟨p,Green51FlatSections.flat_mono (erase_subset _ _) hp⟩⟩,hd⟩
    rw [card_erase_of_mem hx,size];omega

theorem balance {n d e up down : ℕ}
    (u : ∀A∈layer n d,(children A e).card=up)
    (v : ∀B∈layer (n+1) e,(older B d).card=down) :
    (layer n d).card*up=(layer (n+1) e).card*down := by
  apply incidence_uniform
  · intro A ha
    exact (congrArg Finset.card (up_layer (in_layer.mp ha).1.1 e)).trans (u A ha)
  · intro B hb
    exact (congrArg Finset.card (down_layer (in_layer.mp hb).1.1 (in_layer.mp hb).1.2 d)).trans (v B hb)

theorem degree_seventeen {A : Finset V} (n : A.card=17) (s : ¬∃p,FlatAt A p) :
    (extensions A).card=12 := by
  have eq : extensions A=Green51ElevenDeletions.good A := by
    ext x;simp only [extensions,mem_filter,mem_univ,true_and,Green51ElevenDeletions.good_iff n]
  rw [eq];exact Green51ElevenDeletions.twelve n s

theorem mass_seventeen : (layer 17 12).card=1092416614568200064760364923585822720 := by
  have p : layer 17 12=level 17 := by
    ext A;rw [in_layer,in_level];exact ⟨And.left, fun h => ⟨h,degree_seventeen h.1 h.2⟩⟩
  rw [p,level_size,Green51ElevenDeletions.labelled_seventeen]

theorem all_to_seventeen {A : Finset V} (size : A.card=16) : children A 12=extensions A := by
  ext x;simp only [children,mem_filter,and_iff_left_iff_imp]
  intro hx
  obtain ⟨fresh,ok⟩ := (mem_filter.mp hx).2
  exact degree_seventeen (by rw [card_insert_of_notMem fresh,size]) ok

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.all_to_seventeen
