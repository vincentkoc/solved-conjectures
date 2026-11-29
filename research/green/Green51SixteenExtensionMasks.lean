import Green51ElevenExtensionSums
import Green51EncodedSubsetSums
import Green51ExtensionBits

/-! # A bit certificate for the number of admissible insertions -/

namespace Green51SixteenSites
open Finset Green50Downsets Green51FourSpace Green51FrameObstructions Green51ExtensionBits Green51TenDimensions
open scoped Classical

def excluded (a : List ℕ) := a ++ (a.sublistsLen 3).map paritySum ++
  (a.sublistsLen 5).map paritySum ++ (a.sublistsLen 15).map paritySum

def available (a : List ℕ) : Finset (Fin 2048) :=
  let bad := bits (excluded a)
  univ.filter (fun i => bad.testBit i.val≠true)

private theorem available_mem (a : List ℕ) (i : Fin 2048) :
    i∈available a ↔ i.val∉excluded a := by
  change i∈Finset.filter (fun j : Fin 2048 => (bits (excluded a)).testBit j.val≠true) univ ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,ne_eq,bits_spec]

/-- Decoding an available integer label gives exactly the admissible physical insertions. -/
theorem mem_extensions_iff (a : List ℕ) (nd : (a.map (decode 11)).Nodup)
    (low : ∀v∈a,v<2^11) (large : 5≤(sites a).card) (safe : ¬∃p,FlatAt (sites a) p) (i : Fin 2048) :
    maskEquiv 11 i∈extensions (sites a) ↔ i∈available a := by
  classical
  let e := maskEquiv 11
  change e i∈extensions (sites a) ↔ i∈available a
  have enc : encode (e i)=i.val := encode_decode i.isLt
  have one : e i∈sites a ↔ i.val∈a := by
    constructor
    · intro h
      obtain ⟨v,hv,eq⟩ := entry.mp h
      have vv : v=i.val := (encode_decode (low v hv)).symm.trans ((congrArg encode eq).trans enc)
      exact vv ▸ hv
    · intro h;exact entry.mpr ⟨i.val,h,rfl⟩
  have more (j) : e i∈sums (sites a) j ↔ i.val∈(a.sublistsLen j).map paritySum := by
    rw [←enc,←sum_entries a nd low]
    simp only [sums,mem_image,mem_powersetCard]
    constructor
    · rintro ⟨S,⟨hm,c⟩,z⟩;exact ⟨S,hm,c,z⟩
    · rintro ⟨S,hm,c,z⟩;exact ⟨S,⟨hm,c⟩,z⟩
  rw [extension_iff large safe,one,more,more,more]
  rw [available_mem]
  simp only [excluded,List.mem_append,not_or]
  exact ⟨fun ⟨h,k,l,m⟩ => ⟨⟨⟨h,k⟩,l⟩,m⟩,fun ⟨⟨⟨h,k⟩,l⟩,m⟩ => ⟨h,k,l,m⟩⟩

theorem count_extensions (a : List ℕ) (nd : (a.map (decode 11)).Nodup)
    (low : ∀v∈a,v<2^11) (large : 5≤(sites a).card) (safe : ¬∃p,FlatAt (sites a) p) :
    (extensions (sites a)).card=(available a).card := by
  classical
  let e := maskEquiv 11
  have key (i : Fin 2048) : e i∈extensions (sites a) ↔ i∈available a := mem_extensions_iff a nd low large safe i
  apply card_bij (fun x _ => e.symm x)
  · intro x hx;apply (key _).mp;simpa using hx
  · intro _ _ _ _ h;exact e.symm.injective h
  · intro i hi;exact ⟨e i,(key i).mpr hi,e.symm_apply_apply i⟩
end Green51SixteenSites
#print axioms Green51SixteenSites.mem_extensions_iff
#print axioms Green51SixteenSites.count_extensions
