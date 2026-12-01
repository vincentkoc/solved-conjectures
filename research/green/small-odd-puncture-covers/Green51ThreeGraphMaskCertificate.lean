import Green51PunctureCoverCounts
import Green33SyndromeBits
import Green51FourSpaceMasks

/-! # Checking three binary graph sumsets by their derivative images -/

open scoped Pointwise

open Green51FibreGraphs Green51PunctureUnions Green51FourSpace Green33BinaryDirections
open scoped Classical Pointwise

namespace Green51OddGraphCovers

def outputs (f : Fin 3 → Array ℕ) (q h : ℕ) : List ℕ :=
  ([0,1,2] : List (Fin 3)).flatMap (fun i : Fin 3 => (List.range q).map (fun x =>
    (f i)[x]! ^^^ (f i)[x ^^^ h]!))

def checked (f : Fin 3 → Array ℕ) (m : ℕ) :=
  (List.range (2^m)).all (fun h => h==0 || bitMask (outputs f (2^m) h)==2^(2^m)-1)

theorem certified_hits (m : ℕ) (f : Fin 3 → Array ℕ) (ok : checked f m=true) :
    hits (fun i (x : Green51FibreGraphs.Cube m) => decode m ((f i)[encode x]!)) := by
  intro h nh v
  let a := encode h
  let b := encode v
  have na : a≠0 := by intro eq;apply nh;rw [←decode_encode h,show encode h=0 from eq,decode_zero]
  have good := List.all_eq_true.mp ok a (List.mem_range.mpr (encode_lt h))
  have mask : bitMask (outputs f (2^m) a)=2^(2^m)-1 := by simpa [na] using good
  have has : b ∈ outputs f (2^m) a := by
    apply (bitMask_test _ _).mp
    rw [mask,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (encode_lt v)
  obtain ⟨i,_,hx⟩ := List.mem_flatMap.mp has
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp hx
  have small := List.mem_range.mp hk
  refine ⟨i,decode m k,?_⟩
  change decode m ((f i)[encode (decode m k)]!)+decode m ((f i)[encode (decode m k+h)]!)=v
  rw [encode_add,encode_decode small,←decode_xor,show encode h=a from rfl,eq]
  exact decode_encode v

theorem three_graphs (m : ℕ) (f : Fin 3 → Array ℕ) (ok : checked f m=true) :
    possible m 3 :=
  ⟨_,graph_hits _ (certified_hits m f ok)⟩

end Green51OddGraphCovers

#print axioms Green51OddGraphCovers.certified_hits
#print axioms Green51OddGraphCovers.three_graphs
