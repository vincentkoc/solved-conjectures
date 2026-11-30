import Erdos722ExactFreeCycles
import Erdos722SharedFreePairBudget

/-! Charge distinct ordered block pairs only. Coprimality rules out every self-match. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking
open scoped Classical
noncomputable section

theorem unmarked_off_diagonal_labelling {v k : ℕ} [NeZero v] {D : Finset (Finset (Fin v))}
    (des : D.IsBlockDesign 2 k) (cop : v.Coprime k) (room : 2*k≤v)
    (budget : (v/2)*D.offDiag.card<(v-k).choose k) :
    ∃ e : FreePoints (∅ : Finset (Fin v)) ≃ ZMod v,AvoidsAllShifts D ∅ e := by
  classical
  let X := FreePoints (∅ : Finset (Fin v))
  let e : X ≃ ZMod v := Fintype.equivOfCardEq (by simp [X])
  have cx : Fintype.card X=v := by simp [X]
  let I := Fin (v/2) × ↥D.offDiag
  let A (i : I) := freeBlock (∅ : Finset (Fin v)) i.2.val.1
  let B (i : I) := freeBlock (∅ : Finset (Fin v)) i.2.val.2
  let τ (i : I) := turn e (halfStep i.1)
  have sz {T} (hT : T∈D) : (freeBlock (∅ : Finset (Fin v)) T).card=k := by
    simp [freeBlock_card,des.1 T hT]
  have hA (i : I) : (A i).card=k := sz (mem_offDiag.mp i.2.property).1
  have hB (i : I) : (B i).card=k := sz (mem_offDiag.mp i.2.property).2.1
  have rule (i : I) : LongCycles (τ i) ((A i)∩(B i)).card := by
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp i.2.property
    have bounded := common_free_points des ∅ ha hb ne
    have nz := halfStep_ne_zero i.1
    have positive := addOrderOf_pos (halfStep i.1 : ZMod v)
    have n1 : addOrderOf (halfStep i.1 : ZMod v)≠1 := fun h => nz (AddMonoid.addOrderOf_eq_one_iff.mp h)
    apply turn_long
    exact bounded.trans_lt (by omega)
  have prob : (∑ i : I,binomialMatchCost (Fintype.card X) (A i).card)<1 := by
    simp only [cx,hA,binomialMatchCost,sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_coe,I]
    have pos : (0:ℝ)<((v-k).choose k:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt budget
    rw [mul_one_div,div_lt_iff₀ pos,one_mul]
    exact_mod_cast budget
  obtain ⟨g,avoid⟩ := avoid_binomial_matches A B τ (fun i => Or.inl (rule i))
    (fun i => (hA i).trans (hB i).symm) (fun i => by rw [hA,cx];exact room) prob
  let E := g.trans e
  have diff (i : Fin (v/2)) {C T : Finset (Fin v)} (hc : C∈D) (ht : T∈D) (ne : C≠T) :
      (freeBlock ∅ C).map (turn E (halfStep i)).toEmbedding≠freeBlock ∅ T := by
    intro hit
    exact avoid ⟨i,⟨(C,T),mem_offDiag.mpr ⟨hc,ht,ne⟩⟩⟩ ((turn_label_match_iff e g _ _ _).mp hit)
  refine ⟨E,?_⟩
  intro d nz C hc T ht _ _ hit
  by_cases same : C=T
  · subst T
    have dv := order_dvd_invariant_card E d (freeBlock ∅ C) hit
    rw [sz hc] at dv
    have group : addOrderOf d∣v := by simpa using addOrderOf_dvd_card (x:=d)
    have one := Nat.dvd_gcd group dv
    rw [cop] at one
    exact nz (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp one))
  · obtain ⟨i,pos|neg⟩ := halfStep_or_neg nz
    · exact diff i hc ht same (pos.symm ▸ hit)
    · exact diff i ht hc (Ne.symm same) (neg.symm ▸ reverse_turn_match E d hit)

theorem unmarked_cycle_order_twenty_one {D : Finset (Finset (Fin 21))} (des : D.IsBlockDesign 2 5) :
    ExactFreeCycle D ∅ 21 := by
  have count := free_pair_partition des (∅ : Finset (Fin 21))
  simp only [sdiff_empty,card_empty,Nat.sub_zero] at count
  have sz (B) (hB : B∈D) : B.card.choose 2=10 := (des.1 _ hB) ▸ (by decide : Nat.choose 5 2=10)
  rw [sum_congr rfl sz,sum_const,nsmul_eq_mul,show Nat.choose 21 2=210 by decide] at count
  have size : D.card=21 := by
    change D.card*10=210 at count
    omega
  obtain ⟨e,avoid⟩ := unmarked_off_diagonal_labelling des (by decide) (by decide) (by
    rw [offDiag_card,size];decide)
  apply exact_cycle_of_avoidance avoid
  obtain ⟨B,mem⟩ := card_pos.mp (show 0<D.card by omega)
  exact ⟨B,mem,fun h => by have z := card_le_card h;rw [des.1 _ mem,card_empty] at z;omega⟩

#print axioms unmarked_off_diagonal_labelling
#print axioms unmarked_cycle_order_twenty_one
end
end Erdos722.CyclicPacking
