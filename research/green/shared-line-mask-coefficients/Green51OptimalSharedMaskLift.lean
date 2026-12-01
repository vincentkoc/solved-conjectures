import Green51SeedLineFamilySize
import Green51UniformParallelClearance
import Green51FilteredSeedDirections

/-! # A sparse-mask lift using common representatives on parallel lines -/

open scoped Pointwise

open Finset Green51LineProjection Green51MaskLift
open scoped Classical Pointwise

namespace Green51SharedLines

variable {H K : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem shared_mask (two : ∀ h : H,h+h=0) (B : Finset H) (basis : B+B=univ)
    (D : Finset (H × (K × K))) (zero : 0 ∉ D)
    (U V : Finset K) (full : U+V=univ) (h l n : ℕ) (hp : 0 < h)
    (space : D.card+l+(B.card+2) ≤ Fintype.card K)
    (mass : D.card*D.card ≤ l*(h*h+1))
    (phase : (2*D.card*(Fintype.card Kˣ*V.card)+h*((U-U).card+(V-V).card)*Fintype.card K)*4
      ≤ Fintype.card Kˣ*Fintype.card K)
    (size : Fintype.card (H × (K × K)) < 2^n)
    (extra : (B.card+2)*(n*(U.card+D.card*(B.card+2)^2*V.card)) ≤ Fintype.card K)
    (ext : 8*D.card*(B.card+3) ≤ Fintype.card K) :
    ∃ W : Finset (H × (K × K)),W+W=Dᶜ ∧ W.card ≤ (B.card+3)*Fintype.card K := by
  classical
  let I := ↥B ⊕ Bool
  have count : Fintype.card I=B.card+2 := by simp [I,Fintype.card_sum]
  let q := Fintype.card K
  let R := B.card+2
  let L := n*(U.card+D.card*R^2*V.card)
  have sum_cost : R*q+R*L ≤ (B.card+3)*q := by
    calc _ ≤ R*q+q := Nat.add_le_add_left extra _
         _ = _ := by dsimp [R];ring
  obtain ⟨lab,all⟩ := separate_labels two B basis
  obtain ⟨s,clear⟩ := sparse_slopes (I := I) zero h l hp (by rwa [count]) mass
  let A := system lab s \ badEnds lab s D
  have aCap : A.card ≤ R*q := (card_le_card sdiff_subset).trans
    ((size_system lab s).trans_eq (by rw [count]))
  have safe := protect_seed two lab s (fun i => (clear i).1)
  have step (i : I) (_ : i ∈ (univ : Finset I)) (C : Finset (H × (K × K)))
      (clean : Disjoint (C+C) D) (gap : C.card+L ≤ A.card+(univ : Finset I).card*L) :
      ∃ P : Finset (H × (K × K)),C ⊆ P ∧ P.card ≤ C.card+L ∧ Disjoint (P+P) D ∧
        zone lab s D i ⊆ P+P := by
    let Y := labels lab s D i
    let Z := zone lab s D i
    have labelsBudget : Y.card ≤ D.card*R^2 := (label_count lab s D i).trans_eq (by rw [count])
    have cost : n*(U.card+Y.card*V.card) ≤ L :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ labelsBudget) _)
    have pool : C.card+n*(U.card+Y.card*V.card) ≤ (B.card+3)*q := by
      rw [card_univ,count] at gap
      exact ((Nat.add_le_add_left cost _).trans gap).trans
        ((Nat.add_le_add_right aCap _).trans sum_cost)
    have ambient : 2*D.card*(C.card+n*(U.card+Y.card*V.card))*4
        ≤ Fintype.card (H × (K × K)) := by
      calc _ ≤ 2*D.card*((B.card+3)*q)*4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pool)
           _ = (8*D.card*(B.card+3))*q := by ring
           _ ≤ q*q := Nat.mul_le_mul_right q ext
           _ ≤ Fintype.card (H × (K × K)) := by
              rw [Fintype.card_prod,Fintype.card_prod]
              exact Nat.le_mul_of_pos_left _ Fintype.card_pos
    have avoid : Disjoint Z D := disjoint_left.mpr (fun {_} hz d => mem_compl.mp (mem_filter.mp hz).1 d)
    obtain ⟨P,cp,pc,ss,cov⟩ := parallel_clear (s i) U V full Y D C Z two (clear i).1 clean
      avoid (fun _ hz => (mem_filter.mp hz).2) h 2 n (by decide) (fun j _ => (clear i).2 j)
      phase ambient ((card_le_univ _).trans_lt size)
    exact ⟨P,cp,pc.trans (Nat.add_le_add_left cost _),ss,cov⟩
  obtain ⟨W,aw,wc,ww,cov⟩ := series_extension D A univ (zone lab s D) L safe step
  rw [card_univ,count] at wc
  exact ⟨W,zone_complete lab s D W all aw ww (fun i => cov i (mem_univ _)),
    wc.trans ((Nat.add_le_add_right aCap _).trans sum_cost)⟩

end Green51SharedLines

#print axioms Green51SharedLines.shared_mask
