import Erdos722FreeCycleParity
import Erdos722SevenFixedSublineOrbits

/-! The physical permutation fixes every prescribed vertex and acts
transitively on the complement. Its indexed powers give the full packing. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem odd_free_cycle_generator {v : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) (large : 60≤v-U.card) (odd : Odd (v-U.card)) :
    let N := v-U.card
    ∃ g : Perm (Fin v),(∀ x∈U,g x=x) ∧
      (∀ y z : FreePoints U,∃ i<N,(g^i) y.val=z.val) ∧
      Function.Injective (fun i : Fin N => relabel (g^i.val) D) ∧
      (∀ i : Fin N,(relabel (g^i.val) D).IsBlockDesign 2 5) ∧
      ∀ i j : Fin N,i≠j → relabel (g^i.val) D ∩ relabel (g^j.val) D=inside D U := by
  let N := v-U.card
  let : NeZero N := ⟨by dsimp [N];omega⟩
  obtain ⟨e,injective,exactInter⟩ := odd_exact_free_cycle des U large odd
  let g := pointTurn U e 1
  let a (i : Fin N) : ZMod N := i.val
  have inj : Function.Injective a := by
    intro i j eq
    exact Fin.ext (by simpa only [a,ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using congrArg ZMod.val eq)
  have copy (i : Fin N) : relabel (g^i.val) D=copyAt D U e (a i) := by
    rw [show g=pointTurn U e 1 from rfl,pointTurn_power]
    rfl
  refine ⟨g,fun _ hx => pointTurn_fixed _ _ _ hx,generator_transitive_free U e,?_,?_,?_⟩
  · intro i j eq
    exact inj (injective ((copy i).symm.trans (eq.trans (copy j))))
  · exact fun i => relabel_design des _
  · intro i j ne
    rw [copy i,copy j]
    exact exactInter _ _ (fun eq => ne (inj eq))

theorem unmarked_five_cycle_spectrum (v : ℕ) (large : 60≤v) :
    (∃ (D : Finset (Finset (Fin v))) (e : FreePoints (∅ : Finset (Fin v)) ≃ ZMod v),
      D.IsBlockDesign 2 5 ∧ Function.Injective (copyAt D ∅ e) ∧
      ∀ a b : ZMod v,a≠b → Disjoint (copyAt D ∅ e a) (copyAt D ∅ e b)) ↔
      v%20=1 ∨ v%20=5 := by
  constructor
  · rintro ⟨D,_,des,_,_⟩
    exact ((Five.Exact.five_spectrum v).mp ⟨D,des⟩).resolve_left (by omega)
  · intro orders
    obtain ⟨D,des⟩ := (Five.Exact.five_spectrum v).mpr (Or.inr orders)
    have odd : Odd v := Nat.odd_iff.mpr (by omega)
    have cycle : ExactFreeCycle D ∅ v := by
      simpa only [card_empty,Nat.sub_zero] using odd_exact_free_cycle des ∅ (by simpa using large) (by simpa using odd)
    obtain ⟨e,inj,inter⟩ := cycle
    have empty : inside D ∅=∅ := filter_eq_empty_iff.mpr (by
      intro B hb h
      have size := des.1 B hb
      have zero := card_le_card h
      simp only [card_empty] at zero
      omega)
    exact ⟨D,e,des,inj,fun a b ne => disjoint_iff_inter_eq_empty.mpr ((inter a b ne).trans empty)⟩

#print axioms odd_free_cycle_generator
#print axioms unmarked_five_cycle_spectrum
end
end Erdos722.CyclicPacking
