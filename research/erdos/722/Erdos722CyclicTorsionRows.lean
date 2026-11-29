import Erdos722FreeCyclicCoordinates
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic

/-! A periodic subset of prime size in cyclic coordinates is a full fibre
of multiplication by that prime. Distinct full fibres are disjoint. -/
namespace Erdos722.CyclicPacking
open Equiv Finset
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N]

def torsionRow (q : ℕ) (a : ZMod N) : Finset (ZMod N) :=
  univ.filter fun y => q • y = a

theorem torsion_row_card_le {q : ℕ} (positive : 0 < q) (a : ZMod N) :
    (torsionRow q a).card ≤ q := by
  classical
  by_cases h : (torsionRow q a).Nonempty
  · obtain ⟨x,hx⟩ := h
    have ex : q • x = a := (mem_filter.mp hx).2
    let g := (Equiv.addRight (-x)).toEmbedding
    have sub : (torsionRow q a).map g ⊆ (univ.filter fun z : ZMod N => q • z = 0) := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change q • (y + -x) = 0
      rw [nsmul_add,smul_neg,ex,(mem_filter.mp hy).2,add_neg_cancel]
    exact (card_map g).symm ▸ (card_le_card sub).trans (IsAddCyclic.card_nsmul_eq_zero_le positive)
  · simp [not_nonempty_iff_eq_empty.mp h]

def torsionRows (q : ℕ) : Finset (Finset (ZMod N)) :=
  (univ.image (torsionRow q)).filter fun S => S.card = q

theorem torsion_row_capacity (q : ℕ) : (torsionRows (N:=N) q).card * q ≤ N := by
  classical
  let F := torsionRows (N:=N) q
  have apart : (F : Set (Finset (ZMod N))).Pairwise Disjoint := by
    intro A hA B hB ne
    obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hA).1
    obtain ⟨b,_,rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    refine disjoint_left.mpr fun x hx hy => ne ?_
    exact congrArg (torsionRow q) ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have count := card_biUnion apart
  have eq : ∑ S∈F,S.card = F.card*q := by
    calc
      _ = ∑ _S∈F,q := sum_congr rfl fun S hS => (mem_filter.mp hS).2
      _ = _ := by simp
  change F.card*q ≤ N
  rw [←eq,←count]
  simpa using card_le_univ (F.biUnion fun x => x)

#print axioms torsion_row_card_le
#print axioms torsion_row_capacity
end
end Erdos722.CyclicPacking
