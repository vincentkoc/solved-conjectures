import Erdos722PeriodicFreeBlocks
import Erdos722BinomialTraceAvoidance
import Erdos722HalfStepMatches

/-! Off-diagonal matches only involve distinct blocks in the same low
trace fibre. The exceptional permutations are counted before combining
them with the separately charged self-matches. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking
open scoped Classical
noncomputable section

theorem distinct_half_step_events {v : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) (room : 10≤v-U.card) [NeZero (v-U.card)]
    (e : FreePoints U ≃ ZMod (v-U.card)) :
    ∃ H : Finset (Perm (ZMod (v-U.card))), (H.card:ℝ) ≤
      (((v-U.card)/2:ℕ)*binomialTraceCost D U 2 5)*(v-U.card).factorial ∧
      ∀ g∉H,∀ i : Fin ((v-U.card)/2),∀ A∈D,∀ B∈D,A≠B → A∩U=B∩U →
        ¬translateMatch (markedCoordinates e A) (markedCoordinates e B) (turn (Equiv.refl _) (halfStep i)) g := by
  classical
  let N := v-U.card
  let L := LowTraces U 2
  let P (l : L) := ↥(traceFibre D U l.2.val)
  let I := Fin (N/2) × ((l : L) × (P l × P l))
  let A (i : I) := i.2.2.1.val
  let B (i : I) := i.2.2.2.val
  let τ (i : I) := turn (Equiv.refl (ZMod N)) (halfStep i.1)
  let H (i : I) : Finset (Perm (ZMod N)) := if A i=B i then ∅ else
    labelHits (markedCoordinates e (A i)) (markedCoordinates e (B i)) (τ i)
  let c (l : L) := binomialMatchCost N (5-l.1.val)
  have rk (l : L) : l.2.val.card=l.1.val := (mem_powersetCard.mp l.2.property).2
  have sz (l : L) (X : P l) : (markedCoordinates e X.val).card=5-l.1.val := by
    rw [markedCoordinates,card_map,freeBlock_card,des.1 _ (mem_filter.mp X.property).1,
      (mem_filter.mp X.property).2,rk]
  have bound (i : I) : ((H i).card:ℝ)≤c i.2.1*N.factorial := by
    by_cases eq : A i=B i
    · simp only [H,if_pos eq,card_empty,Nat.cast_zero,c,binomialMatchCost]
      positivity
    · have origA := (mem_filter.mp i.2.2.1.property).1
      have origB := (mem_filter.mp i.2.2.2.property).1
      have overlap : ((markedCoordinates e (A i))∩(markedCoordinates e (B i))).card≤1 := by
        unfold markedCoordinates
        rw [←map_inter,card_map]
        exact common_free_points des U origA origB eq
      have ne : (halfStep i.1 : ZMod N)≠0 := halfStep_ne_zero _
      have ord : 1<addOrderOf (halfStep i.1 : ZMod N) := by
        have pos := addOrderOf_pos (halfStep i.1 : ZMod N)
        have notOne : addOrderOf (halfStep i.1 : ZMod N)≠1 := fun h => ne (AddMonoid.addOrderOf_eq_one_iff.mp h)
        omega
      have cardA := sz i.2.1 i.2.2.1
      have cardB := sz i.2.1 i.2.2.2
      have raw := match_times_choose (markedCoordinates e (A i)) (markedCoordinates e (B i)) (τ i)
        (turn_long _ _ (overlap.trans_lt ord)) (cardA.trans cardB.symm)
      simp only [ZMod.card,cardA,A] at raw
      have enough : 5-i.2.1.1.val ≤ N-(5-i.2.1.1.val) := by dsimp [N];omega
      have positive : (0:ℝ)<((N-(5-i.2.1.1.val)).choose (5-i.2.1.1.val):ℝ) := by exact_mod_cast Nat.choose_pos enough
      simp only [H,if_neg eq,c,binomialMatchCost]
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ positive]
      exact_mod_cast raw
  let bad := univ.biUnion H
  refine ⟨bad,?_,?_⟩
  · have cap : (bad.card:ℝ)≤(∑ i : I,c i.2.1)*N.factorial := by
      rw [sum_mul]
      exact (show (bad.card:ℝ)≤∑ i : I,((H i).card:ℝ) by exact_mod_cast card_biUnion_le).trans
        (sum_le_sum fun i _ => bound i)
    rw [sum_within_rows P c] at cap
    simpa only [Fintype.card_fin,Fintype.card_coe,N,L,c,P,binomialTraceCost] using cap
  · intro g good i E hE F hF ne trace hit
    have low : (E∩U).card<2 := by
      by_contra! many
      obtain ⟨S,inc,size⟩ := exists_subset_card_eq many
      exact ne ((des.2 S size).unique ⟨hE,inc.trans inter_subset_left⟩
        ⟨hF,(inc.trans_eq trace).trans inter_subset_left⟩)
    let l : L := ⟨⟨(E∩U).card,low⟩,E∩U,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩
    let a : P l := ⟨E,mem_filter.mpr ⟨hE,rfl⟩⟩
    let b : P l := ⟨F,mem_filter.mpr ⟨hF,trace.symm⟩⟩
    let j : I := ⟨i,l,a,b⟩
    apply good (mem_biUnion.mpr ⟨j,mem_univ _,?_⟩)
    simp only [H,if_neg (show A j≠B j from ne)]
    exact mem_filter.mpr ⟨mem_univ _,hit⟩

#print axioms distinct_half_step_events
end
end Erdos722.CyclicPacking
