import Green51SummedShearRepair
import Green51FilteredSeedDirections

/-! # A binary basis lift with separate charges for successive widths -/

open scoped Pointwise

open Finset Green51LineProjection Green51MaskLift
open scoped Classical Pointwise

namespace Green51SharedLines

variable {H K : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem summed_mask (two : ∀ h : H,h+h=0) (B : Finset H) (basis : B+B=univ)
    (D : Finset (H × (K × K))) (zero : 0 ∉ D) (m b L l n : ℕ) (field : Fintype.card K=2^m)
    (space : D.card+l+(B.card+2) ≤ Fintype.card K) (pair : D.card*D.card ≤ l*((2^(b+L))*(2^(b+L))+1))
    (axes : 2*(b+L+6) ≤ m) (thin : 16*D.card*2^(b+6) ≤ 2^m)
    (size : Fintype.card (H × (K × K)) < 2^n)
    (extra : (B.card+2)*(totalCharge m b L D.card (B.card+2) n) ≤ Fintype.card K)
    (ext : 8*D.card*(B.card+3) ≤ Fintype.card K) :
    ∃ W : Finset (H × (K × K)),W+W=Dᶜ ∧ W.card ≤ (B.card+3)*Fintype.card K := by
  classical
  let I := ↥B ⊕ Bool
  have count : Fintype.card I=B.card+2 := by simp [I,Fintype.card_sum]
  let q := Fintype.card K
  let R := B.card+2
  let price := totalCharge m b L D.card R n
  have sum_cost : R*q+R*price ≤ (B.card+3)*q := by
    calc _ ≤ R*q+q := Nat.add_le_add_left extra _
         _ = _ := by dsimp [R];ring
  obtain ⟨lab,all⟩ := separate_labels two B basis
  obtain ⟨s,clear⟩ := sparse_slopes (I := I) zero (2^(b+L)) l (by positivity) (by rwa [count]) pair
  let A := system lab s \ badEnds lab s D
  have aCap : A.card ≤ R*q := (card_le_card sdiff_subset).trans
    ((size_system lab s).trans_eq (by rw [count]))
  have safe := protect_seed two lab s (fun i => (clear i).1)
  have step (i : I) (_ : i ∈ (univ : Finset I)) (C : Finset (H × (K × K)))
      (clean : Disjoint (C+C) D) (gap : C.card+price ≤ A.card+(univ : Finset I).card*price) :
      ∃ P : Finset (H × (K × K)),C ⊆ P ∧ P.card ≤ C.card+price ∧ Disjoint (P+P) D ∧
        zone lab s D i ⊆ P+P := by
    let Y := labels lab s D i
    let Z := zone lab s D i
    have labelsBudget : Y.card ≤ D.card*R^2 := (label_count lab s D i).trans_eq (by rw [count])
    have pool : C.card+price ≤ (B.card+3)*q := by
      rw [card_univ,count] at gap
      exact gap.trans ((Nat.add_le_add_right aCap _).trans sum_cost)
    have ambient : 8*D.card*(C.card+price) ≤ Fintype.card (H × (K × K)) := by
      calc _ ≤ 8*D.card*((B.card+3)*q) := Nat.mul_le_mul_left _ pool
           _ = (8*D.card*(B.card+3))*q := by ring
           _ ≤ q*q := Nat.mul_le_mul_right q ext
           _ ≤ Fintype.card (H × (K × K)) := by
              rw [Fintype.card_prod,Fintype.card_prod]
              exact Nat.le_mul_of_pos_left _ Fintype.card_pos
    have avoid : Disjoint Z D := disjoint_left.mpr (fun {_} hz d => mem_compl.mp (mem_filter.mp hz).1 d)
    exact transport_charged (s i) Y D C Z m b L R n field two (clear i).1 clean avoid
      (fun _ hz => (mem_filter.mp hz).2) (fun j _ => (clear i).2 j) axes labelsBudget
      thin ((card_le_univ _).trans_lt size) ambient
  obtain ⟨W,aw,wc,ww,cov⟩ := series_extension D A univ (zone lab s D) price safe step
  rw [card_univ,count] at wc
  exact ⟨W,zone_complete lab s D W all aw ww (fun i => cov i (mem_univ _)),
    wc.trans ((Nat.add_le_add_right aCap _).trans sum_cost)⟩

end Green51SharedLines

#print axioms Green51SharedLines.summed_mask
