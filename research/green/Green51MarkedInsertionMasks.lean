import Green51InsertionRelationTypes

/-! # Integer subset-sum masks for counting classified insertions -/

open Finset Green50Downsets Green51SixteenSites Green51PerfectColumns Green51SixteenPhysical
open Green51FourSpace Green51FrameObstructions Green51ExtensionBits Green51TenDimensions
open scoped Classical
namespace Green51CompletionNumbers
local notation "V" => Cube 11

def packed (a : List ℕ) (j : ℕ) := bits ((a.sublistsLen j).map paritySum)

theorem sum_bit (a : List ℕ) (nd : (a.map (decode 11)).Nodup) (low : ∀v∈a,v<2^11) (j : ℕ) (y : V) :
    (packed a j).testBit (encode y)=true ↔ y∈sums (sites a) j := by
  rw [packed,bits_spec,←sum_entries a nd low]
  simp only [sums,mem_image,mem_powersetCard]
  exact ⟨fun ⟨T,s,c,z⟩ => ⟨T,⟨s,c⟩,z⟩,fun ⟨T,⟨s,c⟩,z⟩ => ⟨T,s,c,z⟩⟩

private theorem old_mark (A : Finset V) (j : ℕ) :
    (subsets A j).Nonempty ↔ (0:V)∈sums A j := by
  constructor
  · rintro ⟨T,h⟩;obtain ⟨sz,z⟩ := mem_filter.mp h;exact mem_image.mpr ⟨T,sz,z⟩
  · intro h;obtain ⟨T,sz,z⟩ := mem_image.mp h;exact ⟨T,mem_filter.mpr ⟨sz,z⟩⟩

def degreeMask (a : List ℕ) (i : ℕ) :=
  if (packed a 10).testBit 0 || (packed a 9).testBit i then 0
  else if (packed a 12).testBit 0 || (packed a 11).testBit i then 32 else 28

theorem mask_eq (a : List ℕ) (nd : (a.map (decode 11)).Nodup) (low : ∀v∈a,v<2^11)
    (i : Fin 2048) (out : maskEquiv 11 i∉sites a) :
    degreeMask a i=degreeAfter (sites a) (maskEquiv 11 i) := by
  have enc : encode (maskEquiv 11 i)=i.val := encode_decode i.isLt
  have ez : encode (0:V)=0 := by
    simpa only [decode_zero] using (encode_decode (n:=11) (m:=0) (by decide))
  have key (j : ℕ) : (subsets (insert (maskEquiv 11 i) (sites a)) (j+1)).Nonempty ↔
       ((packed a (j+1)).testBit 0 || (packed a j).testBit i.val)=true := by
    rw [relation_insert_iff out,old_mark,Bool.or_eq_true,←sum_bit a nd low,←sum_bit a nd low,enc,ez]
  change (if _ then _ else _)=(if _ then _ else _)
  simp only [show 10=9+1 by decide,show 12=11+1 by decide,key 9,key 11]

noncomputable def children (A : Finset V) (d : ℕ) :=
  (extensions A).filter (fun x => (extensions (insert x A)).card=d)

set_option maxRecDepth 6000 in
theorem count_children (a : List ℕ) (nd : (a.map (decode 11)).Nodup) (low : ∀v∈a,v<2^11)
    (n : (sites a).card=15) (safe : ¬∃p,FlatAt (sites a) p) (d : ℕ) :
    (children (sites a) d).card=((available a).filter (fun i => degreeMask a i.val=d)).card := by
  let e := maskEquiv 11
  have both (i : Fin 2048) := (mem_extensions_iff a nd low (by omega) safe i).symm
  have key (i : Fin 2048) : e i∈children (sites a) d ↔ i∈(available a).filter (fun v : Fin 2048 => degreeMask a v.val=d) := by
    rw [children,mem_filter,mem_filter,←both]
    apply and_congr_right
    intro yes
    have hit := (both i).mp yes
    have eq := (mask_eq a nd low i (mem_filter.mp hit).2.1).trans (degreeAfter_eq n hit)
    rw [eq]
  apply card_bij (fun x _ => e.symm x)
  · intro x hx;apply (key _).mp;simpa using hx
  · intro _ _ _ _ eq;exact e.symm.injective eq
  · intro i hi;exact ⟨e i,(key i).mpr hi,e.symm_apply_apply i⟩

end Green51CompletionNumbers
#print axioms Green51CompletionNumbers.count_children
