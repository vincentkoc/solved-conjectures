import Green39SpacingLowerBounds
import Mathlib.Combinatorics.Enumerative.Composition

/-! # Weak compositions encode the empty sites between successive occupied residues -/

open Finset
open scoped Classical

namespace Green39CompositionSlack

abbrev slack (p k : ℕ) := {f : Fin k →₀ ℕ // f ∈ (univ : Finset (Fin k)).finsuppAntidiag (p-k)}

def gap {p k : ℕ} (c : Composition p) (h : c.length=k) (i : Fin k) : ℕ :=
  c.blocksFun (Fin.cast h.symm i)

theorem sum_gap {p k : ℕ} (c : Composition p) (h : c.length=k) : ∑ i, gap c h i = p := by
  subst k
  simp [gap]

theorem gap_pos {p k : ℕ} (c : Composition p) (h : c.length=k) (i : Fin k) : 0 < gap c h i :=
  c.one_le_blocksFun _

noncomputable def encode {p k : ℕ} (c : Composition p) (h : c.length=k) : slack p k := by
  let f : Fin k →₀ ℕ := Finsupp.onFinset univ (fun i => gap c h i-1) (fun i _ => mem_univ i)
  refine ⟨f,mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩⟩
  have restore (i : Fin k) : f i+1 = gap c h i := by
    have := gap_pos c h i
    change gap c h i-1+1=gap c h i
    omega
  have total := sum_gap c h
  simp_rw [← restore] at total
  rw [sum_add_distrib] at total
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at total
  change (∑ i, f i) = p-k
  omega

@[simp] theorem encode_apply {p k : ℕ} (c : Composition p) (h : c.length=k) (i : Fin k) :
    (encode c h).1 i = gap c h i-1 := rfl

def decode {p k : ℕ} (room : k ≤ p) (f : slack p k) : Composition p where
  blocks := List.ofFn fun i => f.1 i+1
  blocks_pos := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    omega
  blocks_sum := by
    rw [List.sum_ofFn, sum_add_distrib]
    have total := (mem_finsuppAntidiag.mp f.2).1
    change (∑ i, f.1 i) = p-k at total
    simp [total, Nat.sub_add_cancel room]

@[simp] theorem decode_length {p k : ℕ} (room : k ≤ p) (f : slack p k) :
    (decode room f).length=k := by simp [Composition.length, decode]

@[simp] theorem decoded_gap {p k : ℕ} (room : k ≤ p) (f : slack p k) (i : Fin k) :
    gap (decode room f) (decode_length room f) i=f.1 i+1 := by
  simp [gap, Composition.blocksFun, decode, List.get_eq_getElem]
  rfl

noncomputable def equivalence {p k : ℕ} (room : k ≤ p) :
    {c : Composition p // c.length=k} ≃ slack p k where
  toFun c := encode c.1 c.2
  invFun f := ⟨decode room f, decode_length room f⟩
  left_inv c := by
    obtain ⟨c,h⟩ := c
    subst k
    apply Subtype.ext
    apply Composition.ext
    change (List.ofFn fun i : Fin c.length => (encode c rfl).1 i+1) = c.blocks
    rw [← c.ofFn_blocksFun]
    apply congrArg List.ofFn
    funext i
    rw [encode_apply]
    have := c.one_le_blocksFun i
    change c.blocksFun i-1+1=c.blocksFun i
    omega
  right_inv f := by
    apply Subtype.ext
    ext i
    simp

#print axioms sum_gap
#print axioms encode_apply
#print axioms decoded_gap
#print axioms equivalence

end Green39CompositionSlack
