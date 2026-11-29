import Green51NineteenSpectrum

/-! # Coning an affine-three-space-free set in eleven dimensions -/
open Finset Green50Downsets Green51TenDimensions Green51PairedTypes
open scoped Pointwise
namespace Green51ElevenCone
local notation "F" => ZMod 2
abbrev Base := Cube 11
abbrev Ambient := Cube 12

def zeroLayer (x : Base) : Ambient := Fin.cons 0 x
def embed : Base ↪ Ambient := ⟨zeroLayer,fun _ _ h => funext (fun i => congrFun h i.succ)⟩
def apex : Ambient := Fin.cons 1 0
def cone (B : Finset Base) := insert apex (B.map embed)

theorem fresh (B : Finset Base) : apex∉B.map embed := by
  rintro h
  obtain ⟨b,_,eq⟩ := mem_map.mp h
  exact zero_ne_one (congrFun eq 0 : (0:F)=1)

theorem card (B : Finset Base) : (cone B).card=B.card+1 := by
  rw [cone,card_insert_of_notMem (fresh B),card_map]

theorem project_zero (B : Finset Base) (S : Finset Ambient) (sub : S⊆cone B)
    (zero : (∑ x∈S,x)=0) : ∃ T⊆B, T.card=S.card ∧ (∑ x∈T,x)=0 := by
  classical
  have outside : apex∉S := by
    intro hit
    have rem : S.erase apex⊆B.map embed := fun x hx =>
      (mem_insert.mp (sub (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have vanish : ∑ x∈S.erase apex,x 0=0 := sum_eq_zero fun x hx => by
      obtain ⟨b,_,rfl⟩ := mem_map.mp (rem hx)
      rfl
    have all := congrFun zero 0
    rw [Finset.sum_apply] at all
    have slice := S.add_sum_erase (fun x => x 0) hit
    rw [show apex 0=1 from rfl,vanish,add_zero,all] at slice
    exact one_ne_zero slice
  have inside : S⊆B.map embed := fun x hx =>
    (mem_insert.mp (sub hx)).resolve_left (fun e => outside (e ▸ hx))
  let T := B.filter (fun b => embed b∈S)
  have back : T.map embed=S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hb).2
    · intro h
      obtain ⟨b,hb,rfl⟩ := mem_map.mp (inside h)
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨hb,h⟩,rfl⟩
  refine ⟨T,filter_subset ..,(card_map embed).symm.trans (congrArg Finset.card back),?_⟩
  funext i
  have eq := congrFun zero i.succ
  rw [←back,Finset.sum_apply,Finset.sum_map] at eq
  rw [Finset.sum_apply]
  exact eq

theorem cone_avoids (B : Finset Base) (large : 5≤B.card) (avoid : ¬∃ p,FlatAt B p) :
    ¬∃ p,FlatAt (cone B) p := by
  intro bad
  have size := card B
  apply avoid
  apply (Green51AffineRankTest.affine_iff B large).mpr
  rcases (Green51AffineRankTest.affine_iff (cone B) (by omega)).mp bad with small|largeSet
  · obtain ⟨S,sub,sz,z⟩ := small
    obtain ⟨T,sub',sz',z'⟩ := project_zero B S sub z
    exact Or.inl ⟨T,sub',by omega,z'⟩
  · obtain ⟨S,sub,sz,z,_⟩ := largeSet
    obtain ⟨T,sub',sz',z'⟩ := project_zero B S sub z
    exact Or.inr ⟨T,sub',sz'.trans sz,z',by
      simpa [Base,Cube] using Submodule.finrank_le (directions T)⟩

end Green51ElevenCone
#print axioms Green51ElevenCone.cone_avoids
