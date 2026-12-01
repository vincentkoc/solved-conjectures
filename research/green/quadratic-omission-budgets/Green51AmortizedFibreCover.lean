import Green51SingleBinCost

/-! # Summing individual class charges over all affected fibres -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem indexed_bin (D : Finset (Q × K)) (Y : Finset Q) {j : Q} (hj : j ∈ Y) (b L : ℕ)
    (bound : mass D j ≤ 2^(b+L)) : ∃ i ≤ L, j ∈ bin D Y b (b+i) := by
  obtain ⟨e,le,mem⟩ := bin_cover D Y hj b (b+L) bound
  by_cases lo : e ≤ b
  · obtain ⟨_,val⟩ := mem_filter.mp mem
    rw [if_pos lo] at val
    exact ⟨0,Nat.zero_le _,mem_filter.mpr ⟨hj,by simpa using val⟩⟩
  · let i := e-b
    have eq : b+i=e := by dsimp [i];omega
    exact ⟨i,by omega,eq.symm ▸ mem⟩

theorem amortized_rows (D T Z : Finset (Q × K)) (Y : Finset Q) (m b L R n : ℕ)
    (field : Fintype.card K=2^m) (two : ∀ i : Q,i+i=0) (safe : ∀ d ∈ D,d.1≠0)
    (clean : Disjoint (T+T) D) (allow : Disjoint Z D) (rows : ∀ z ∈ Z,z.1 ∈ Y)
    (bound : ∀ j ∈ Y,mass D j ≤ 2^(b+L)) (axes : 2*(b+L+6) ≤ m) (count : Y.card ≤ D.card*R^2)
    (thin : 16*D.card*2^(b+6) ≤ 2^m) (size : Z.card < 2^n)
    (ambient : 8*D.card*(T.card+totalCharge m b L D.card R n) ≤ Fintype.card (Q × K)) :
    ∃ W : Finset (Q × K),T ⊆ W ∧ W.card ≤ T.card+totalCharge m b L D.card R n ∧
      Disjoint (W+W) D ∧ Z ⊆ W+W := by
  classical
  let targets (i : ℕ) := Z.filter fun z => z.1 ∈ bin D Y b (b+i)
  let cost (i : ℕ) := charge m b i D.card R n
  have total : ∑ i ∈ range (L+1),cost i ≤ totalCharge m b L D.card R n :=
    charge_sum (by omega) _ _ _
  have step (i : ℕ) (hi : i ∈ range (L+1)) (U : Finset (Q × K)) (ss : Disjoint (U+U) D)
      (cap : U.card+cost i ≤ T.card+∑ v ∈ range (L+1),cost v) := by
    have le : i ≤ L := Nat.le_of_lt_succ (mem_range.mp hi)
    have pool := cap.trans (Nat.add_le_add_left total T.card)
    exact fill_charged_bin D U (targets i) Y m b i R n field two safe ss
      (allow.mono_left (filter_subset _ _)) (fun z hz => (mem_filter.mp hz).2)
      (by omega) count thin ((card_filter_le ..).trans_lt size) ((Nat.mul_le_mul_left _ pool).trans ambient)
  obtain ⟨W,inc,wc,ss,hit⟩ := extend_family D T (range (L+1)) targets cost clean step
  refine ⟨W,inc,wc.trans (Nat.add_le_add_left total _),ss,fun z hz => ?_⟩
  obtain ⟨i,hi,mem⟩ := indexed_bin D Y (rows z hz) b L (bound _ (rows z hz))
  exact hit i (mem_range.mpr (Nat.lt_succ_of_le hi)) (mem_filter.mpr ⟨hz,mem⟩)

end Green51SharedLines

#print axioms Green51SharedLines.indexed_bin
#print axioms Green51SharedLines.amortized_rows
