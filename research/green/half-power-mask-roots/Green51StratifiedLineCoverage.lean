import Green51PartitionedRepairRows
import Green51OmissionFibreBins
import Green51OneBinRepair
import Green51SeedLineFamilySize

/-! # A common bound for repairing all fibre sizes in a projection -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def binSize (m b d R n : ℕ) := n*(2^(m-(b+6))+d*(R^2*2^(b+6)+256))

theorem fill_bin (D T Z : Finset (Q × K)) (Y : Finset Q) (m b e R n : ℕ)
    (field : Fintype.card K=2^m) (two : ∀ i : Q,i+i=0) (safe : ∀ d ∈ D,d.1≠0)
    (clean : Disjoint (T+T) D) (allow : Disjoint Z D) (rows : ∀ z ∈ Z,z.1 ∈ bin D Y b e)
    (axes : 2*(max b e+6) ≤ m) (count : Y.card ≤ D.card*R^2)
    (thin : 16*D.card*2^(b+6) ≤ 2^m) (size : Z.card < 2^n)
    (ambient : 8*D.card*(T.card+binSize m b D.card R n) ≤ Fintype.card (Q × K)) :
    ∃ W : Finset (Q × K),T ⊆ W ∧ W.card ≤ T.card+binSize m b D.card R n ∧
      Disjoint (W+W) D ∧ Z ⊆ W+W := by
  classical
  let S := bin D Y b e
  let l := max b e+6
  have le : l ≤ m := by dsimp [l];omega
  have split : m-l+l=m := Nat.sub_add_cancel le
  obtain ⟨A,B,full,ac,bc,aa,bb⟩ := binary_split (K := K) (m-l) l (by rwa [split])
  have sc : S.card ≤ D.card*R^2 := (card_le_card (filter_subset _ _)).trans count
  obtain ⟨g,gp,ph,cost⟩ := bin_parameters m b e S.card D.card R axes sc (bin_budget D Y) thin
  let _ : NeZero g := ⟨Nat.ne_of_gt gp⟩
  have units : Fintype.card Kˣ=2^m-1 := by
    rw [←Nat.card_eq_fintype_card,Nat.card_units,Nat.card_eq_fintype_card,field]
  have budget : n*(Fintype.card (Fin g)*A.card+S.card*B.card) ≤ binSize m b D.card R n := by
    rw [Fintype.card_fin,ac,bc]
    exact Nat.mul_le_mul_left _ cost
  have room : 2*D.card*(T.card+n*(Fintype.card (Fin g)*A.card+S.card*B.card))*(2*2)
      ≤ Fintype.card (Q × K) := by
    calc
      _ ≤ 2*D.card*(T.card+binSize m b D.card R n)*(2*2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _))
      _ = 8*D.card*(T.card+binSize m b D.card R n) := by ring
      _ ≤ _ := ambient
  obtain ⟨W,inc,wc,ss,hit⟩ := fill_colours (C := Fin g) D T Z S A B full two safe clean allow rows
    (2^(max b e)) 2 n (by decide) size (fun j hj => bin_bound D Y hj)
    (by simpa only [Fintype.card_fin,aa,bb,ac,bc,l,field,units] using ph) room
  exact ⟨W,inc,wc.trans (Nat.add_le_add_left budget _),ss,hit⟩

theorem fill_bins (D T Z : Finset (Q × K)) (Y : Finset Q) (m b M R n : ℕ)
    (field : Fintype.card K=2^m) (two : ∀ i : Q,i+i=0) (safe : ∀ d ∈ D,d.1≠0)
    (clean : Disjoint (T+T) D) (allow : Disjoint Z D) (rows : ∀ z ∈ Z,z.1 ∈ Y)
    (bound : ∀ j ∈ Y,mass D j ≤ 2^M) (axes : 2*(max b M+6) ≤ m) (count : Y.card ≤ D.card*R^2)
    (thin : 16*D.card*2^(b+6) ≤ 2^m) (size : Z.card < 2^n)
    (ambient : 8*D.card*(T.card+(M+1)*binSize m b D.card R n) ≤ Fintype.card (Q × K)) :
    ∃ W : Finset (Q × K),T ⊆ W ∧ W.card ≤ T.card+(M+1)*binSize m b D.card R n ∧
      Disjoint (W+W) D ∧ Z ⊆ W+W := by
  classical
  let targets (e : ℕ) := Z.filter fun x => x.1 ∈ bin D Y b e
  let L := binSize m b D.card R n
  have step (e : ℕ) (he : e ∈ range (M+1)) (U : Finset (Q × K)) (ss : Disjoint (U+U) D)
      (cap : U.card+L ≤ T.card+(range (M+1)).card*L) := by
    have le : e ≤ M := Nat.le_of_lt_succ (mem_range.mp he)
    have h : max b e ≤ max b M := max_le_max_left b le
    have room : 8*D.card*(U.card+L) ≤ Fintype.card (Q × K) :=
      (Nat.mul_le_mul_left _ (by simpa only [card_range] using cap)).trans ambient
    exact fill_bin D U (targets e) Y m b e R n field two safe ss
      (allow.mono_left (filter_subset _ _)) (fun z hz => (mem_filter.mp hz).2)
      (by omega) count thin ((card_filter_le ..).trans_lt size) room
  obtain ⟨W,inc,wc,ss,hit⟩ := series_extension D T (range (M+1)) targets L clean step
  refine ⟨W,inc,by simpa only [card_range] using wc,ss,fun z hz => ?_⟩
  obtain ⟨e,he,mem⟩ := bin_cover D Y (rows z hz) b M (bound _ (rows z hz))
  exact hit e (mem_range.mpr (Nat.lt_succ_of_le he)) (mem_filter.mpr ⟨hz,mem⟩)

end Green51SharedLines

#print axioms Green51SharedLines.fill_bin
#print axioms Green51SharedLines.fill_bins
