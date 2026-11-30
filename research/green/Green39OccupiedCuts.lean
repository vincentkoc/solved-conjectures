import Green39RootedSampleCuts
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel

/-! # The occupied residues of consecutive composition blocks -/

open Finset Green39RootedSampleCuts
open scoped Classical

namespace Green39OccupiedCuts

variable {p : ℕ}

def atCut (c : Composition p) (i : ℕ) : ZMod p := (c.sizeUpTo i : ZMod p)

def samples (c : Composition p) : Finset (ZMod p) :=
  (univ : Finset (Fin c.length)).image fun i : Fin c.length => atCut c i

theorem before_end (c : Composition p) (i : Fin c.length) : c.sizeUpTo i < p :=
  (c.sizeUpTo_strict_mono i.isLt).trans_le (c.sizeUpTo_le _)

theorem decoded [NeZero p] (c : Composition p) : decode c.toCompositionAsSet=samples c := by
  ext z
  change z ∈ univ.filter (fun a => site p a ∈ c.boundaries) ↔ _
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := mem_map.mp h
    have values := congrArg Fin.val eq
    change c.sizeUpTo i=z.val at values
    have less : (i:ℕ) < c.length := by
      by_contra! big
      rw [c.sizeUpTo_ofLength_le _ big] at values
      have := z.val_lt
      omega
    refine mem_image.mpr ⟨⟨i.val,less⟩, mem_univ _,?_⟩
    change (c.sizeUpTo i : ZMod p)=z
    rw [values, ZMod.natCast_zmod_val]
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    apply mem_map.mpr
    refine ⟨i.castSucc,mem_univ _,Fin.ext ?_⟩
    change c.sizeUpTo i=(atCut c i).val
    exact (ZMod.val_natCast_of_lt (before_end c i)).symm

theorem occupied (c : Composition p) (i : Fin c.length) : atCut c i ∈ samples c :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem successor {k : ℕ} (i : Fin k) :
    (finRotate k i).val = if i.val+1 < k then i.val+1 else 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases h : i.val < n
    · rw [if_pos (by omega)]
      obtain ⟨j,hj⟩ := i
      rw [finRotate_of_lt h]
    · have eq : i=Fin.last n := Fin.ext (by have := i.isLt; change i.val=n;omega)
      simp [eq]

theorem end_cut (c : Composition p) (i : Fin c.length) :
    atCut c ((i:ℕ)+1)=atCut c (finRotate _ i) := by
  rw [successor]
  split
  · rfl
  · have last : (i:ℕ)+1=c.length := by have := i.isLt; omega
    simp [last, atCut]

theorem end_occupied (c : Composition p) (i : Fin c.length) :
    atCut c i+(c.blocksFun i : ZMod p) ∈ samples c := by
  rw [show atCut c i+(c.blocksFun i : ZMod p)=atCut c ((i:ℕ)+1) by
    simp [atCut,c.sizeUpTo_succ' i], end_cut]
  exact occupied c _

/-- The interior of each individual gap is empty even for the block that ends at zero. -/
theorem between (c : Composition p) (i : Fin c.length) {j : ℕ}
    (positive : 0 < j) (short : j < c.blocksFun i) :
    atCut c i+(j:ZMod p) ∉ samples c := by
  intro h
  obtain ⟨u,_,eq⟩ := mem_image.mp h
  have bound : c.sizeUpTo i+j < p := by
    have step := c.sizeUpTo_succ' i
    have le := c.sizeUpTo_le (i.val+1)
    omega
  have v := congrArg ZMod.val eq
  change ((c.sizeUpTo u : ℕ):ZMod p).val = ((c.sizeUpTo i:ZMod p)+(j:ZMod p)).val at v
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt bound, ZMod.val_natCast_of_lt (before_end c u)] at v
  by_cases le : u.val ≤ i.val
  · have := c.monotone_sizeUpTo le
    omega
  · have low : i.val+1 ≤ u.val := by omega
    have := c.monotone_sizeUpTo low
    have := c.sizeUpTo_succ' i
    omega

#print axioms decoded
#print axioms end_cut
#print axioms end_occupied
#print axioms between

end Green39OccupiedCuts
