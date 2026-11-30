import Green39BlockDirection

/-! # Two blocks with uniformly bounded mixed expansion in a finite abelian group -/

open Finset Green39ExpansionQuotients Green39BlockDirection Green39LowBoundarySegments Green39OneStepBoundaries
open scoped Classical Pointwise

namespace Green39UniformAbelianBlocks
variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private theorem round (b : ℕ) {h : ℕ} (hp : 0<h) :
    b ≤ h*(b ⌈/⌉ h) ∧ h*(b ⌈/⌉ h) < b+h := by
  refine ⟨(ceilDiv_le_iff_le_mul hp).mp le_rfl,?_⟩
  rw [Nat.ceilDiv_eq_add_pred_div,mul_comm]
  have bound := Nat.div_mul_le_self (b+h-1) h
  omega

theorem blocks {k L : ℕ} (kp : 0<k) (fit : k≤Fintype.card G) (budget : L≤Fintype.card G) :
    ∃ U B : Finset G, k≤U.card ∧ L≤B.card ∧ (B+(U-U)+U).card ≤ L+4*k := by
  classical
  by_cases room : k<Fintype.card G
  · obtain ⟨H,e,small,big⟩ := exists_direction (G:=G) kp room
    let h := Nat.card H
    let c := k ⌈/⌉ h
    let l := L ⌈/⌉ h
    have hp : 0<h := Nat.card_pos
    have dims : Fintype.card G = h*Fintype.card (G ⧸ H) := by
      have eq := H.card_eq_card_quotient_mul_card_addSubgroup
      simpa [h,Nat.card_eq_fintype_card,Nat.mul_comm] using eq
    have cf : c ≤ addOrderOf e := (ceilDiv_le_iff_le_mul hp).mpr big.le
    have lf : l ≤ Fintype.card (G ⧸ H) := (ceilDiv_le_iff_le_mul hp).mpr (budget.trans_eq dims)
    obtain ⟨W,wc,cut⟩ := prescribed (fun t : G ⧸ H => t+e) lf
    let P := segment e c
    have pc : P.card=c := segment_card cf
    refine ⟨lift H P,lift H W,?_,?_,?_⟩
    · rw [lift_card,pc];exact (round k hp).1
    · rw [lift_card,wc];exact (round L hp).1
    have hsmall : h ≤ k := small
    have positive : 0<c := by
      by_contra! bad
      have zero : c=0 := by omega
      have lb : k≤h*c := (round k hp).1
      simp [zero] at lb
      omega
    have prior : h*(c-1) ≤ k := by
      have hlt : h*c < k+h := (round k hp).2
      rw [Nat.mul_sub_one];omega
    have volume : h*l < L+h := (round L hp).2
    calc
      _ ≤ (lift H (W+(P-P)+P)).card := card_le_card (lift_buffer H W P)
      _ = h*(W+(P-P)+P).card := lift_card H _
      _ ≤ h*(l+3*(c-1)) := Nat.mul_le_mul_left _ (by simpa only [wc,P] using buffered e W cut c)
      _ ≤ _ := by
        rw [Nat.mul_add,show h*(3*(c-1))=3*(h*(c-1)) by ring]
        omega
  · exact ⟨univ,univ,by simpa using fit,by simpa using budget,
      (card_le_univ _).trans (by omega)⟩

#print axioms blocks

end Green39UniformAbelianBlocks
