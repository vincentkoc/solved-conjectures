import SplitDominationAttachments

/-! Consecutive blocks of pendant vertices achieve every intermediate order. -/

set_option pp.fullNames true

namespace Arxiv.«2107.00295».SplitSpectrum

open Finset SimpleGraph

def allocate {k r t : ℕ} (hr : 0 < r) (ht : t ≤ k*r) (u : Fin t) : Fin k :=
  ⟨u.val/r,(Nat.div_lt_iff_lt_mul hr).mpr (u.isLt.trans_le ht)⟩

theorem allocated_le {k r t : ℕ} (hr : 0 < r) (ht : t ≤ k*r) (c : Fin k) :
    (fibre (allocate hr ht) c).card ≤ r := by
  let s := fibre (allocate hr ht) c
  let f (u : s) : Fin r := ⟨u.val.val%r,Nat.mod_lt _ hr⟩
  have hf : Function.Injective f := by
    intro u v he
    have hu : u.val.val/r=c.val := congrArg Fin.val (mem_filter.mp u.property).2
    have hv : v.val.val/r=c.val := congrArg Fin.val (mem_filter.mp v.property).2
    have he' : u.val.val%r=v.val.val%r := congrArg Fin.val he
    apply Subtype.ext
    apply Fin.ext
    calc
      _ = u.val.val%r+r*(u.val.val/r) := (Nat.mod_add_div _ _).symm
      _ = v.val.val%r+r*(v.val.val/r) := by rw [he',hu,hv]
      _ = _ := Nat.mod_add_div _ _
  simpa [s] using Fintype.card_le_of_injective f hf

theorem allocated_full {k r t : ℕ} (hk : 0 < k) (hr : 0 < r) (ht : t ≤ k*r) (hl : r ≤ t) :
    (fibre (allocate hr ht) ⟨0,hk⟩).card=r := by
  let c : Fin k := ⟨0,hk⟩
  let s := fibre (allocate hr ht) c
  apply (allocated_le hr ht c).antisymm
  let f (i : Fin r) : s := ⟨⟨i.val,i.isLt.trans_le hl⟩,mem_filter.mpr ⟨mem_univ _,by
    exact Fin.ext (Nat.div_eq_of_lt i.isLt)⟩⟩
  have hf : Function.Injective f := fun i j he => Fin.ext (congrArg (fun z : s => z.val.val) he)
  simpa [s,c] using Fintype.card_le_of_injective f hf

theorem allocated_degree {k r t : ℕ} (hk : 2 ≤ k) (hr : 0 < r) (ht : t ≤ k*r) (hl : r ≤ t) :
    (attachment (allocate hr ht)).maxDegree=k-1+r := by
  let f := allocate hr ht
  let c : Fin k := ⟨0,by omega⟩
  apply le_antisymm
  · apply maxDegree_le_of_forall_degree_le
    rintro (v|v)
    · rw [degree_core,Fintype.card_fin]
      exact Nat.add_le_add_left (allocated_le hr ht v) _
    · rw [degree_leaf]
      omega
  · have hh := (attachment f).degree_le_maxDegree (.inl c)
    rw [degree_core,Fintype.card_fin,allocated_full (by omega) hr ht hl] at hh
    exact hh

#print axioms Arxiv.«2107.00295».SplitSpectrum.allocated_degree

end Arxiv.«2107.00295».SplitSpectrum
