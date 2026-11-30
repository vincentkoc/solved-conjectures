import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.ZMod.Basic

/-! # Rooted cyclic samples as compositions of the circumference -/

open Finset
open scoped Classical

namespace Green39RootedSampleCuts

variable {p : ℕ} [NeZero p]

/-- The terminal residue is represented by zero; the extra boundary `p` is separate. -/
def site (p : ℕ) [NeZero p] : ZMod p ↪ Fin (p+1) where
  toFun z := ⟨z.val, Nat.lt_succ_of_lt z.val_lt⟩
  inj' := fun _ _ eq => ZMod.val_injective p (congrArg Fin.val eq)

private theorem site_ne_last (z : ZMod p) : site p z ≠ Fin.last p := by
  intro eq
  have h := congrArg Fin.val eq
  change z.val=p at h
  exact (Nat.ne_of_lt z.val_lt) h

def encode (A : Finset (ZMod p)) (h : 0∈A) : CompositionAsSet p where
  boundaries := insert (Fin.last p) (A.map (site p))
  zero_mem := by
    have eq : site p 0 = 0 := Fin.ext ZMod.val_zero
    rw [← eq]
    exact mem_insert_of_mem (mem_map.mpr ⟨0,h,rfl⟩)
  getLast_mem := mem_insert_self ..

def decode (c : CompositionAsSet p) : Finset (ZMod p) :=
  univ.filter fun z => site p z ∈ c.boundaries

@[simp] theorem rooted (c : CompositionAsSet p) : 0∈decode c := by
  have eq : site p 0 = 0 := Fin.ext ZMod.val_zero
  simp [decode,eq]

@[simp] theorem length (A : Finset (ZMod p)) (h : 0∈A) : (encode A h).length=A.card := by
  have absent : Fin.last p ∉ A.map (site p) := by
    intro m
    obtain ⟨a,_,eq⟩ := mem_map.mp m
    exact site_ne_last a eq
  simp [encode, CompositionAsSet.length, card_insert_of_notMem absent]

@[simp] theorem decode_encode (A : Finset (ZMod p)) (h : 0∈A) : decode (encode A h)=A := by
  ext a
  simp [decode, encode, site_ne_last]

@[simp] theorem encode_decode (c : CompositionAsSet p) : encode (decode c) (rooted c)=c := by
  apply CompositionAsSet.ext
  ext i
  change i∈insert (Fin.last p) ((decode c).map (site p)) ↔ i∈c.boundaries
  by_cases last : i=Fin.last p
  · subst i; simp
  · have lt : i.val < p := by
      have bound := i.isLt
      by_contra! hl
      exact last (Fin.ext (by change i.val=p;omega))
    let z : ZMod p := i.val
    have eq : site p z=i := Fin.ext (ZMod.val_natCast_of_lt lt)
    rw [← eq]
    simp [site_ne_last,decode]

/-- Rooting fixes the first cut. The number of occupied residues is the number of gaps. -/
noncomputable def equivalence (p k : ℕ) [NeZero p] :
    {A : Finset (ZMod p) // A.card=k ∧ 0∈A} ≃ {c : Composition p // c.length=k} where
  toFun A := ⟨(encode A.1 A.2.2).toComposition, by simpa using A.2.1⟩
  invFun c := ⟨decode c.1.toCompositionAsSet, by
    refine ⟨?_, rooted _⟩
    rw [← length _ (rooted _), encode_decode, Composition.toCompositionAsSet_length, c.2]⟩
  left_inv A := by
    apply Subtype.ext
    change decode (encode A.1 A.2.2).toComposition.toCompositionAsSet = A.1
    rw [show (encode A.1 A.2.2).toComposition.toCompositionAsSet=encode A.1 A.2.2 from
      (compositionEquiv p).apply_symm_apply _, decode_encode]
  right_inv c := by
    apply Subtype.ext
    change (encode (decode c.1.toCompositionAsSet) _).toComposition=c.1
    rw [encode_decode]
    exact (compositionEquiv p).symm_apply_apply _

theorem cardinality (p k : ℕ) [NeZero p] :
    Fintype.card {A : Finset (ZMod p) // A.card=k ∧ 0∈A} =
      Fintype.card {c : Composition p // c.length=k} := Fintype.card_congr (equivalence p k)

#print axioms length
#print axioms decode_encode
#print axioms encode_decode
#print axioms equivalence
#print axioms cardinality

end Green39RootedSampleCuts
