import Green51CubeCoverageDeviation

/-! # Counting extra missing sums and represented forbidden sums separately -/

open scoped Pointwise

open Finset Green53BasisHoles
open scoped Classical Pointwise BigOperators

namespace Green51MaskApproximation

noncomputable def asymmetric_masks (n d k u f : ℕ) : Finset (Finset (Cube n)) := by
  classical
  exact (((univ : Finset (Cube n)).erase 0).powersetCard d).filter (fun D =>
    ∃ W : Finset (Cube n),W.card ≤ k ∧ (D ∩ (W+W)).card ≤ u ∧ (Dᶜ \ (W+W)).card ≤ f)

private def low_subsets {V : Type*} [DecidableEq V] (S : Finset V) (h : ℕ) :=
  (range (h+1)).biUnion fun i => S.powersetCard i

private theorem low_mem {V : Type*} [DecidableEq V] {S T : Finset V} {h : ℕ}
    (inc : T ⊆ S) (cap : T.card ≤ h) : T ∈ low_subsets S h :=
  mem_biUnion.mpr ⟨T.card,mem_range.mpr (Nat.lt_succ_of_le cap),mem_powersetCard.mpr ⟨inc,rfl⟩⟩

private theorem low_count {V : Type*} [DecidableEq V] (S : Finset V) (h a : ℕ) (cap : S.card ≤ a) :
    (low_subsets S h).card ≤ ∑ i ∈ range (h+1),a.choose i := by
  calc _ ≤ ∑ i ∈ range (h+1),(S.powersetCard i).card := card_biUnion_le
       _ ≤ _ := sum_le_sum (fun i _ => by simp only [card_powersetCard]; exact Nat.choose_le_choose i cap)

theorem asymmetric_count (n d k u f : ℕ) :
    (asymmetric_masks n d k u f).card ≤
      (∑ j ∈ range (k+1),(almost_full n j (d+f)).card) *
      ((∑ i ∈ range (f+1),(d+f).choose i)*(∑ i ∈ range (u+1),(Fintype.card (Cube n)).choose i)) := by
  classical
  let roots := (range (k+1)).biUnion (fun j => almost_full n j (d+f))
  let hole (W : Finset (Cube n)) := (W+W)ᶜ
  let plus := low_subsets (univ : Finset (Cube n)) u
  let outputs (W : Finset (Cube n)) :=
    ((low_subsets (hole W) f) ×ˢ plus).image (fun x => (hole W \ x.1) ∪ x.2)
  have cover : asymmetric_masks n d k u f ⊆ roots.biUnion outputs := by
    intro D hd
    obtain ⟨dm,W,card,spurious,extra⟩ := mem_filter.mp hd
    have size := (mem_powersetCard.mp dm).2
    let B := hole W \ D
    let A := D \ hole W
    have bc : B.card ≤ f := by
      have eq : B=Dᶜ \ (W+W) := by ext x;simp [B,hole,and_comm]
      rw [eq];exact extra
    have ac : A.card ≤ u := by
      have eq : A=D ∩ (W+W) := by ext x;simp [A,hole]
      rw [eq];exact spurious
    have hcap : (hole W).card ≤ d+f := by
      have inc : hole W ⊆ D ∪ B := by intro x hx;by_cases yes : x ∈ D
                                      · exact mem_union_left _ yes
                                      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,yes⟩)
      exact (card_le_card inc).trans ((card_union_le ..).trans (by rw [size]; exact Nat.add_le_add_left bc _))
    have member : W ∈ roots := mem_biUnion.mpr ⟨W.card,mem_range.mpr (Nat.lt_succ_of_le card),
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hcap⟩⟩
    apply mem_biUnion.mpr ⟨W,member,?_⟩
    exact mem_image.mpr ⟨(B,A),mem_product.mpr ⟨low_mem sdiff_subset bc,low_mem (subset_univ _) ac⟩,
      by ext x;simp only [B,A,mem_union,mem_sdiff];tauto⟩
  let L := (∑ i ∈ range (f+1),(d+f).choose i)*(∑ i ∈ range (u+1),(Fintype.card (Cube n)).choose i)
  have bounded (W : Finset (Cube n)) (hw : W ∈ roots) : (outputs W).card ≤ L := by
    obtain ⟨j,_,inroot⟩ := mem_biUnion.mp hw
    have cap : (hole W).card ≤ d+f := (mem_filter.mp inroot).2
    calc _ ≤ ((low_subsets (hole W) f) ×ˢ plus).card := card_image_le
         _ = _ := card_product _ _
         _ ≤ L := Nat.mul_le_mul (low_count _ _ _ cap) (low_count _ _ _ (card_univ : (univ : Finset (Cube n)).card = _).le)
  calc _ ≤ (roots.biUnion outputs).card := card_le_card cover
       _ ≤ ∑ W ∈ roots,(outputs W).card := card_biUnion_le
       _ ≤ ∑ _W ∈ roots,L := sum_le_sum bounded
       _ = roots.card*L := by simp
       _ ≤ _ := Nat.mul_le_mul_right _ (card_biUnion_le ..)

end Green51MaskApproximation

#print axioms Green51MaskApproximation.asymmetric_count
