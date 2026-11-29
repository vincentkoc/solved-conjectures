import Green51AllDenseCenters
import Green51RichCircuitSlices

/-! # Counting directions outside the span of the dense translations -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise symmDiff
namespace Green51CircuitContraction
open Green51GirthFrame
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- Each quotient fibre outside the two spans contributes at most four times the rank excess plus four. -/
theorem exceptional_directions {D C : Finset G} (m : ShortestOddCircuit D C) (e : ℕ)
    (rank : Module.finrank F G ≤ Module.finrank F (Submodule.span F (C : Set G)) + e) :
    let Y := centers D C (4 * (e + 1) + 1)
    let K := Submodule.span F (Y : Set G)
    let W := Submodule.span F (C : Set G)
    (D.filter fun x => x ∉ K ⊔ W).card ≤ 2^e * (4 * (e + 1)) := by
  classical
  let W := Submodule.span F (C : Set G)
  let Y := centers D C (4 * (e + 1) + 1)
  let K := Submodule.span F (Y : Set G)
  let E := D.filter fun x => x ∉ K ⊔ W
  let π := W.mkQ
  let rows (q : G ⧸ W) := E.filter fun x => π x = q
  have bound (q : G ⧸ W) : (rows q).card ≤ 4 * (e + 1) := by
    by_contra! big
    obtain ⟨a, ha⟩:= card_pos.mp (show 0 < (rows q).card by omega)
    obtain ⟨ae, aq⟩:= mem_filter.mp ha
    have sub : rows q ⊆ D.filter fun x => π x = π a := fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1, (mem_filter.mp hz).2.trans aq.symm⟩
    have c := card_le_card sub
    obtain ⟨t, ta, I, ic, sz, inside⟩ := rich_fibre m π W.ker_mkQ a (by omega)
    have many : I ⊆ choices D C t := fun i hi => mem_filter.mpr ⟨ic hi, inside i hi⟩
    have tm : t ∈ Y := mem_filter.mpr ⟨mem_univ _, by have := card_le_card many; omega⟩
    have kernel : a + t ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (by
      change π (a + t) = 0
      rw [map_add, ta, ZModModule.add_self])
    have k : a ∈ K ⊔ W := Submodule.mem_sup.mpr ⟨t, Submodule.subset_span tm, a + t, kernel, by
      rw [add_left_comm, ZModModule.add_self, add_zero]⟩
    exact (mem_filter.mp ae).2 k
  have dd := W.finrank_quotient_add_finrank
  change Module.finrank F G ≤ Module.finrank F W + e at rank
  have cardQ : Fintype.card (G ⧸ W) ≤ 2^e := by
    rw [Module.card_eq_pow_finrank (K:= F), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change E.card ≤ _
  calc
    E.card = ∑ q, (rows q).card := card_eq_sum_card_fiberwise fun x _ => mem_univ (π x)
    _ ≤ ∑ _q : G ⧸ W, 4 * (e + 1) := sum_le_sum (fun q _ => bound q)
    _ = Fintype.card (G ⧸ W) * (4 * (e + 1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cardQ

end Green51CircuitContraction
#print axioms Green51CircuitContraction.exceptional_directions
