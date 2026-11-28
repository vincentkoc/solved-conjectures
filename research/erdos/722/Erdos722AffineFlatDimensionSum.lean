import Erdos722CountBinaryAffineFlats

/-! # Summing a size-dependent quantity over the affine flats of a binary cube -/
namespace Erdos722.BinaryFlats
open Finset FourPoint
open scoped Classical
noncomputable section

theorem empty_closed (d : ℕ) : Closed (∅ : Finset (Cube d)) := by
  intro x hx
  exact (notMem_empty x hx).elim

/-- The empty set contributes separately. All nonempty closed sets are grouped
by the binary logarithm of their cardinality. -/
theorem sum_by_dimension (d : ℕ) (g : ℕ → ℕ) :
    (∑ C : Finset (Cube d), if Closed C then g C.card else 0)=
      g 0+∑ r∈range (d+1), flatNumber (2^d) r*g (2^r) := by
  let A := (univ : Finset (Finset (Cube d))).filter Closed
  let S := A.erase ∅
  have empty : (∅ : Finset (Cube d))∈A := mem_filter.mpr ⟨mem_univ _,empty_closed d⟩
  have props (C) (hc : C∈S) : Closed C ∧ C.Nonempty := by
    obtain ⟨ne,inside⟩ := mem_erase.mp hc
    exact ⟨(mem_filter.mp inside).2,nonempty_iff_ne_empty.mpr ne⟩
  have dim (C) (hc : C∈S) := closed_card_power (props C hc).1 (props C hc).2
  have into (C) (hc : C∈S) : Nat.log 2 C.card∈range (d+1) := by
    apply mem_range.mpr
    have le : C.card≤2^d := by simpa only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin] using card_le_univ C
    have pw : 2^Nat.log 2 C.card≤2^d := (dim C hc).ge.trans le
    exact Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pw)
  have fibre (r : ℕ) : S.filter (fun C => Nat.log 2 C.card=r)=flatClass d r := by
    ext C
    constructor
    · intro hc
      obtain ⟨hs,eq⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_univ _,(props C hs).1,eq ▸ dim C hs⟩
    · intro hc
      obtain ⟨law,size⟩ := (mem_filter.mp hc).2
      have pos : C.Nonempty := card_pos.mp (by rw [size];positivity)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨pos.ne_empty,mem_filter.mpr ⟨mem_univ _,law⟩⟩,
        by rw [size,Nat.log_pow (by decide)]⟩
  have rest : (∑ C∈S, g C.card)=∑ r∈range (d+1), flatNumber (2^d) r*g (2^r) := by
    rw [←sum_fiberwise_of_maps_to into (fun C => g C.card)]
    apply sum_congr rfl
    intro r _
    rw [fibre,sum_congr rfl (fun C h => congrArg g (mem_filter.mp h).2.2),
      sum_const,nsmul_eq_mul,Nat.cast_id,flat_class_card]
  rw [←sum_filter]
  change (∑ C∈A, g C.card)=_
  calc
    _=g (∅ : Finset (Cube d)).card+∑ C∈S, g C.card :=
      (sum_erase_add _ _ empty).symm.trans (add_comm ..)
    _=_ := by rw [card_empty,rest]

#print axioms empty_closed
#print axioms sum_by_dimension
end
end Erdos722.BinaryFlats
