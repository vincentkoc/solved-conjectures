import Green39ErodedCoverCatalogue

/-! # Counting the possible expansions and their shadow descriptors -/

open Finset Green39ProgressionErosion Green39ErodedCoverCatalogue
open scoped Classical Pointwise

namespace Green39SparseExpansionCatalogue

variable {p : ℕ} [Fact p.Prime]

theorem length {d : ZMod p} (nz : d ≠ 0) {k : ℕ} (fit : k ≤ p) : (interval d k).card=k := by
  unfold interval
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  change i • d=j • d at eq
  simp only [nsmul_eq_mul] at eq
  have modEq := (ZMod.natCast_eq_natCast_iff' i j p).mp ((mul_left_inj' nz).mp eq)
  rwa [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le fit),Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le fit)] at modEq

theorem difference {G : Type*} [AddCommGroup G] [DecidableEq G] (d : G) (k : ℕ) :
    ((-interval d k)-(-interval d k)).card  ≤  2*k := by
  let I := interval d k
  have gap {u v : ℕ} (h : v ≤ u) : (u-v) • d=u • d-v • d :=
    eq_sub_of_add_eq (by rw [←add_nsmul,Nat.sub_add_cancel h])
  have sub : (-I)-(-I) ⊆ I ∪ -I := by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_neg.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_neg.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    by_cases le : i ≤ j
    · apply mem_union_left
      exact mem_image.mpr ⟨j-i,mem_range.mpr (lt_of_le_of_lt (Nat.sub_le ..) (mem_range.mp hj)),by rw [gap le];abel⟩
    · apply mem_union_right
      apply mem_neg.mpr
      refine ⟨(i-j) • d,mem_image.mpr ⟨i-j,mem_range.mpr (lt_of_le_of_lt (Nat.sub_le ..) (mem_range.mp hi)),rfl⟩,?_⟩
      rw [gap (by omega : j ≤ i)]
      abel
  have cap : I.card ≤ k := by simpa [I,interval] using (card_image_le (s:=range k) (f:=fun i => i • d))
  have h := (card_le_card sub).trans (card_union_le I (-I))
  rw [card_neg] at h
  change ((-I)-(-I)).card  ≤  2*k
  omega

noncomputable def shapes (d : ZMod p) (k m : ℕ) :=
  (range (m/(k-1)+1)).biUnion (family d k m)

theorem shape_mem (d : ZMod p) (T : Finset (ZMod p)) {m k : ℕ} (kp : 2 ≤ k)
    (nt : T.Nonempty) (thin : (T+interval d k).card ≤ m) : T+interval d k ∈ shapes d k m := by
  let U := T+interval d k
  let j := (ends U d).card
  have score := Green39ProgressionErosion.card T d k
  have jj : j*(k-1) ≤ m := by
    change (ends (T+interval d k) d).card*(k-1) ≤ m
    omega
  apply mem_biUnion.mpr
  refine ⟨j,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).mpr jj)),?_⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,thin,T,nt,rfl⟩

theorem shape_count {d : ZMod p} (nz : d ≠ 0) (k m : ℕ) :
    (shapes d k m).card  ≤  (m/(k-1)+1)*(2*p^(2*(m/(k-1)))) := by
  unfold shapes
  apply (card_biUnion_le_card_mul _ _ _ ?_).trans_eq (by rw [card_range])
  intro j hj
  apply (size nz k m j).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))))

noncomputable def masks (p : ℕ) [NeZero p] (b : ℕ) := (range (min p b+1)).biUnion fun j => (univ : Finset (ZMod p)).powersetCard j

theorem mask_mem {b : ℕ} (C : Finset (ZMod p)) (few : C.card ≤ b) : C ∈ masks p b := by
  have le : C.card ≤ p := by simpa only [ZMod.card] using card_le_univ C
  exact mem_biUnion.mpr ⟨C.card,mem_range.mpr (Nat.lt_succ_of_le (le_min le few)),mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

theorem mask_count (b : ℕ) : (masks p b).card ≤ (p+1)*p^b := by
  unfold masks
  refine (card_biUnion_le_card_mul _ _ (p^b) ?_).trans ?_
  · intro j hj
    rw [card_powersetCard,card_univ,ZMod.card]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_right ..)))
  · rw [card_range]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (min_le_left ..))

#print axioms length
#print axioms difference
#print axioms shape_mem
#print axioms shape_count
#print axioms mask_mem
#print axioms mask_count

end Green39SparseExpansionCatalogue
