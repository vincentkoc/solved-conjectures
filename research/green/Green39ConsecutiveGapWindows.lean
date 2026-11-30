import Green39OccupiedCuts
import Green39CyclicMarkCharts

/-! # Reading the neighbouring spacings of a marked cyclic residue -/

open Finset Green39OccupiedCuts Green39CyclicMarkCharts Green39GapMarkFootprints
open scoped Classical

namespace Green39ConsecutiveGapWindows

variable {p : ℕ}

def forward (A : Finset (ZMod p)) (z : ZMod p) (r : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ r → z+(j:ZMod p) ∉ A

def backward (A : Finset (ZMod p)) (z : ZMod p) (l : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ l → z-(j:ZMod p) ∉ A

theorem block_iff (A : Finset (ZMod p)) (z : ZMod p) (l r : ℕ) :
    Disjoint A (block z 0 l r) ↔ backward A z l ∧ forward A z r := by
  constructor
  · intro dis
    constructor
    · intro j pos le ha
      apply disjoint_left.mp dis ha
      apply mem_image.mpr
      refine ⟨-(j:ℤ), ?_, ?_⟩
      · simp only [vacant,mem_erase,mem_Icc];omega
      · push_cast; abel
    · intro j pos le ha
      apply disjoint_left.mp dis ha
      apply mem_image.mpr
      refine ⟨(j:ℤ), ?_, ?_⟩
      · simp only [vacant,mem_erase,mem_Icc];omega
      · simp
  · rintro ⟨left,right⟩
    apply disjoint_left.mpr
    intro x hx hw
    obtain ⟨i,hi,eq⟩ := mem_image.mp hw
    obtain ⟨nz,rng⟩ := mem_erase.mp hi
    obtain ⟨lo,hi⟩ := mem_Icc.mp rng
    by_cases pos : 0 < i
    · have eqn : (i.toNat:ℤ)=i := Int.toNat_of_nonneg pos.le
      have cast := congrArg (fun u : ℤ => (u:ZMod p)) eqn
      apply right i.toNat (by omega) (by omega)
      simpa only [← eq, ← cast, Int.cast_natCast] using hx
    · have eqn : ((-i).toNat:ℤ) = -i := Int.toNat_of_nonneg (by omega)
      have cast := congrArg (fun u : ℤ => (u:ZMod p)) eqn
      push_cast at cast
      apply left (-i).toNat (by omega) (by omega)
      rwa [cast,sub_neg_eq_add,eq]

theorem end_value (c : Composition p) (i : Fin c.length) :
    atCut c ((i:ℕ)+1)=atCut c i+(c.blocksFun i : ZMod p) := by
  simp [atCut,c.sizeUpTo_succ' i]

theorem right_gap (c : Composition p) (i : Fin c.length) (r : ℕ) :
    forward (samples c) (atCut c i) r ↔ r < c.blocksFun i := by
  constructor
  · intro h
    by_contra! long
    exact h _ (c.one_le_blocksFun i) long (end_occupied c i)
  · intro short j pos le
    exact between c i pos (le.trans_lt short)

theorem left_gap (c : Composition p) (i : Fin c.length) (l : ℕ) :
    backward (samples c) (atCut c ((i:ℕ)+1)) l ↔ l < c.blocksFun i := by
  constructor
  · intro h
    by_contra! long
    apply h _ (c.one_le_blocksFun i) long
    rw [end_value,add_sub_cancel_right]
    exact occupied c i
  · intro short j pos le
    have diff := between c i (j:=c.blocksFun i-j) (by omega) (by omega)
    rw [end_value]
    convert diff using 2
    rw [Nat.cast_sub (by omega : j ≤ c.blocksFun i)]
    abel

theorem at_end (c : Composition p) (i : Fin c.length) (l r : ℕ) :
    Disjoint (samples c) (block (atCut c ((i:ℕ)+1)) 0 l r) ↔
      l < c.blocksFun i ∧ r < c.blocksFun (finRotate _ i) := by
  rw [block_iff, left_gap, end_cut, right_gap]

#print axioms block_iff
#print axioms right_gap
#print axioms left_gap
#print axioms at_end

end Green39ConsecutiveGapWindows
