import Green51HeavyBinColourCost
import Green51GeometricWidthCharges
import Green51StratifiedLineCoverage

/-! # Repairing one projection bin with its own cost -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem fill_charged_bin (D T Z : Finset (Q × K)) (Y : Finset Q) (m b i R n : ℕ)
    (field : Fintype.card K=2^m) (two : ∀ i : Q,i+i=0) (safe : ∀ d ∈ D,d.1≠0)
    (clean : Disjoint (T+T) D) (allow : Disjoint Z D) (rows : ∀ z ∈ Z,z.1 ∈ bin D Y b (b+i))
    (axes : 2*(b+i+6) ≤ m) (count : Y.card ≤ D.card*R^2)
    (thin : 16*D.card*2^(b+6) ≤ 2^m) (size : Z.card < 2^n)
    (ambient : 8*D.card*(T.card+charge m b i D.card R n) ≤ Fintype.card (Q × K)) :
    ∃ W : Finset (Q × K),T ⊆ W ∧ W.card ≤ T.card+charge m b i D.card R n ∧
      Disjoint (W+W) D ∧ Z ⊆ W+W := by
  classical
  let S := bin D Y b (b+i)
  let l := b+i+6
  have le : l ≤ m := by dsimp [l];omega
  have split : m-l+l=m := Nat.sub_add_cancel le
  obtain ⟨A,B,full,ac,bc,aa,bb⟩ := binary_split (K := K) (m-l) l (by rwa [split])
  have sc : S.card ≤ D.card*R^2 := (card_le_card (filter_subset _ _)).trans count
  obtain ⟨g,gp,ph,cost⟩ := charged_parameters m b i S.card D.card R axes sc
    (fun hi => bin_budget D Y (b := b) (e := b+i) (by omega)) thin
  let _ : NeZero g := ⟨Nat.ne_of_gt gp⟩
  have units : Fintype.card Kˣ=2^m-1 := by
    rw [←Nat.card_eq_fintype_card,Nat.card_units,Nat.card_eq_fintype_card,field]
  have budget : n*(Fintype.card (Fin g)*A.card+S.card*B.card) ≤ charge m b i D.card R n := by
    rw [Fintype.card_fin,ac,bc]
    exact Nat.mul_le_mul_left _ cost
  have room : 2*D.card*(T.card+n*(Fintype.card (Fin g)*A.card+S.card*B.card))*(2*2)
      ≤ Fintype.card (Q × K) := by
    calc
      _ ≤ 2*D.card*(T.card+charge m b i D.card R n)*(2*2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _))
      _ = 8*D.card*(T.card+charge m b i D.card R n) := by ring
      _ ≤ _ := ambient
  obtain ⟨W,inc,wc,ss,hit⟩ := fill_colours (C := Fin g) D T Z S A B full two safe clean allow rows
    (2^(b+i)) 2 n (by decide) size (fun j hj => by simpa only [max_eq_right (Nat.le_add_right b i)] using bin_bound D Y hj)
    (by simpa only [Fintype.card_fin,aa,bb,ac,bc,l,field,units] using ph) room
  exact ⟨W,inc,wc.trans (Nat.add_le_add_left budget _),ss,hit⟩

end Green51SharedLines

#print axioms Green51SharedLines.fill_charged_bin
