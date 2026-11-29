import Erdos722CyclicTracePower
import Erdos722FreeCyclicCoordinates

/-! A single cyclic labelling of the free points simultaneously avoids
external block matches for every sufficiently large-order difference. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking
open scoped Classical
noncomputable section

private theorem match_of_turn {X : Type*} {N : ℕ} (e : X ≃ ZMod N) (g : Perm X)
    (A B : Finset X) (d : ZMod N) (hit : A.map (turn (g.trans e) d).toEmbedding=B) :
    translateMatch A B (turn e d) g := by
  rw [translateMatch,←hit,map_map,map_map]
  congr 1
  ext x
  simp [turn_apply]

def GoodShift {v N : ℕ} (D : Finset (Finset (Fin v))) (U : Finset (Fin v)) (t : ℕ)
    (d : ZMod N) : Prop :=
  t-1<addOrderOf d ∧ ∀ A∈D,¬A⊆U → ¬addOrderOf d∣(freeBlock U A).card

theorem goodShift_of_long {v N t k : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (U : Finset (Fin v)) (tk : t≤k) {d : ZMod N}
    (long : k<addOrderOf d) : GoodShift D U t d := by
  refine ⟨by omega,?_⟩
  intro A hA outside dv
  obtain ⟨x,hx,out⟩ := not_subset.mp outside
  have non : (freeBlock U A).Nonempty := ⟨⟨x,out⟩,mem_subtype.mpr hx⟩
  have bound := Nat.le_of_dvd (card_pos.mpr non) dv
  rw [freeBlock_card,design.1 _ hA] at bound
  omega

theorem cyclic_labelling {v t k a : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (gap : 2*t≤k) (U : Finset (Fin v))
    (room : 4*k≤v-U.card) (free : 0<v-U.card) (ap : 0<a) (fraction : v≤a*(v-U.card))
    (budget : (v-U.card)*orbitConstant a t k<v^(k-2*t)) :
    ∃ e : FreePoints U ≃ ZMod (v-U.card),∀ d : ZMod (v-U.card),GoodShift D U t d →
      ∀ A∈D,∀ B∈D,¬A⊆U → A∩U=B∩U →
        (freeBlock U A).map (turn e d).toEmbedding≠freeBlock U B := by
  classical
  let N := v-U.card
  let : NeZero N := ⟨free.ne'⟩
  let e : FreePoints U ≃ ZMod N := Fintype.equivOfCardEq (by simp [N])
  let L := (univ : Finset (ZMod N)).filter (GoodShift D U t)
  have usable : Fintype.card L≤N := by
    rw [Fintype.card_coe]
    exact (card_filter_le ..).trans_eq (by simp)
  have funds : Fintype.card L*orbitConstant a t k<v^(k-2*t) :=
    (Nat.mul_le_mul_right _ usable).trans_lt budget
  have uv : U.card≤v := by simpa using card_le_univ U
  obtain ⟨g,avoid⟩ := external_avoidance design (by omega) U (fun d : L => turn e d.val)
    (fun d => turn_long _ _ (mem_filter.mp d.property).2.1) (by
      intro d A hA outside h stable
      have dv := order_dvd_invariant_card e d.val ((freeBlock U A).map h.toEmbedding) stable
      rw [card_map] at dv
      exact (mem_filter.mp d.property).2.2 A hA outside dv) room free
    (cost_below_one uv free fraction ap gap funds)
  refine ⟨g.trans e,?_⟩
  intro d hd A hA B hB outside tr hit
  let j : L := ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  exact avoid j A hA B hB outside tr (match_of_turn e g _ _ _ hit)

#print axioms goodShift_of_long
#print axioms cyclic_labelling
end
end Erdos722.CyclicPacking
