import Green33MeanFullCells
import Green33KernelCoverageError
import Green33ApproximateCovers

open Finset Green33LayerSlides Green33KernelLaw Green33ApproximateCovers
open scoped Pointwise BigOperators
namespace Green33RobustKernel
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

def labelsOfSize (π : H →+ ZMod m) (T : Finset H) (j : ℕ) : Finset (ZMod m) :=
  univ.filter fun i => (layer π T i).card=j

def thickLabels (π : H →+ ZMod m) (T : Finset H) : Finset (ZMod m) :=
  univ.filter fun i => 2 ≤ (layer π T i).card

/-- A viable row with a singleton label needs a full opposite layer.
All remaining viable rows use two distinct labels of size at least two. -/
theorem viable_locations (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H) :
    viableRows π T ⊆ (labelsOfSize π T 1 + labelsOfSize π T (Fintype.card π.ker)) ∪
      strictSums (thickLabels π T) := by
  intro x hx
  obtain ⟨i,lo,fill⟩ := (mem_filter.mp hx).2
  let j := x-i
  have ij : i+j=x := by dsimp [j]; abel
  have diff : i ≠ j := fun e => (mem_filter.mp lo).2.ne (congrArg ZMod.val e)
  have cap : Fintype.card π.ker ≤ (layer π T i).card*(layer π T j).card :=
    fill.ge.trans card_add_le
  have pos := Fintype.card_pos (α := π.ker)
  have nonzero := Nat.pos_of_mul_pos_left (pos.trans_le cap)
  have positive := Nat.pos_of_mul_pos_right (pos.trans_le cap)
  have mk (z : ZMod m) (n : ℕ) (eq : (layer π T z).card=n) : z ∈ labelsOfSize π T n :=
    mem_filter.mpr ⟨mem_univ _,eq⟩
  by_cases a : (layer π T i).card=1
  · have b := (fiber_capacity π onto T j).antisymm (by simpa [a] using cap)
    exact mem_union_left _ (mem_add.mpr ⟨i,mk _ _ a,j,mk _ _ b,ij⟩)
  by_cases b : (layer π T j).card=1
  · have e := (fiber_capacity π onto T i).antisymm (by simpa [b] using cap)
    exact mem_union_left _ (mem_add.mpr ⟨j,mk _ _ b,i,mk _ _ e,(add_comm ..).trans ij⟩)
  apply mem_union_right _ (mem_strictSums.mpr ⟨i,?_,j,?_,diff,ij⟩)
  · exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  · exact mem_filter.mpr ⟨mem_univ _,by omega⟩
#print axioms viable_locations

theorem size_slot_bound (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H) :
    (viableRows π T).card ≤ (labelsOfSize π T 1).card*(labelsOfSize π T (Fintype.card π.ker)).card +
      (thickLabels π T).card.choose 2 := by
  apply (card_le_card (viable_locations π onto T)).trans
  apply (card_union_le _ _).trans (Nat.add_le_add card_add_le _)
  simpa only [strictSums,card_powersetCard] using (card_image_le (s := (thickLabels π T).powersetCard 2) (f := pairSum))
#print axioms size_slot_bound

omit [DecidableEq H] in
private theorem split_three (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H)
    (degree : Fintype.card π.ker ≤ 3) :
    T.card = (labelsOfSize π T 1).card + 2*(labelsOfSize π T 2).card + 3*(labelsOfSize π T 3).card ∧
    (thickLabels π T).card = (labelsOfSize π T 2).card + (labelsOfSize π T 3).card := by
  let b (i : ZMod m) := (layer π T i).card
  have cap (i : ZMod m) : b i ≤ 3 := (fiber_capacity π onto T i).trans degree
  have total : ∑ i, b i = T.card := by
    simpa [b,layer] using sum_card_fiberwise_eq_card_filter T (univ : Finset (ZMod m)) π
  have eq (i : ZMod m) : b i = (if b i=1 then 1 else 0)+2*(if b i=2 then 1 else 0)+3*(if b i=3 then 1 else 0) := by
    have h := cap i
    split_ifs <;> omega
  have dense (i : ZMod m) : (if 2 ≤ b i then 1 else 0) = (if b i=2 then 1 else 0)+(if b i=3 then 1 else 0) := by
    have h := cap i
    split_ifs <;> omega
  constructor
  · rw [←total]
    simp only [labelsOfSize,card_filter,b] at *
    simpa only [sum_add_distrib,←mul_sum] using sum_congr (s₁ := (univ : Finset (ZMod m))) rfl (fun i _ => eq i)
  · simpa only [thickLabels,labelsOfSize,card_filter,← sum_add_distrib] using
      (sum_congr (s₁ := (univ : Finset (ZMod m))) rfl (fun i _ => dense i))

/-- At kernel order two the deficit measures the imbalance between
singleton and double layers, with the distinct-pair correction. -/
theorem double_slot_bound (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H)
    (degree : Fintype.card π.ker=2) :
    6*((viableRows π T).card : ℝ) +
      (((labelsOfSize π T 1).card : ℝ)-(labelsOfSize π T 2).card)^2 + 3*(labelsOfSize π T 2).card ≤ (T.card : ℝ)^2 := by
  obtain ⟨sz,thick⟩ := split_three π onto T (by omega)
  have empty : labelsOfSize π T 3 = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro i _ h
    have c := fiber_capacity π onto T i
    omega
  rw [empty,card_empty] at sz thick
  simp only [mul_zero,add_zero] at sz thick
  have slots := size_slot_bound π onto T
  rw [degree,thick] at slots
  have r : ((viableRows π T).card : ℝ) ≤ _ := Nat.cast_le (α:=ℝ).mpr slots
  push_cast [Nat.cast_choose_two] at r
  rw [sz]
  push_cast
  nlinarith [double_slot_identity ((labelsOfSize π T 1).card : ℝ) (labelsOfSize π T 2).card]
#print axioms double_slot_bound

/-- At kernel order three an endpoint family has negligible singleton
and full layers. The linear last term comes from strict mixed pairs. -/
theorem triple_slot_bound (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H)
    (degree : Fintype.card π.ker=3) :
    let a : ℝ := (labelsOfSize π T 1).card
    let b : ℝ := (labelsOfSize π T 2).card
    let c : ℝ := (labelsOfSize π T 3).card
    8*((viableRows π T).card : ℝ)+(a-c)^2+4*c^2+4*b*(a+c)+4*(b+c) ≤ (T.card : ℝ)^2 := by
  dsimp only
  obtain ⟨sz,thick⟩ := split_three π onto T degree.le
  have slots := size_slot_bound π onto T
  rw [degree,thick] at slots
  have r : ((viableRows π T).card : ℝ) ≤ _ := Nat.cast_le (α:=ℝ).mpr slots
  push_cast [Nat.cast_choose_two] at r
  rw [sz]
  push_cast
  nlinarith [triple_slot_identity ((labelsOfSize π T 1).card : ℝ) (labelsOfSize π T 2).card (labelsOfSize π T 3).card]
#print axioms triple_slot_bound

/-- The labels carrying at least two elements form a strict approximate
quotient basis at the endpoint. Both its size loss and its missing
viable residues are controlled by the same finite deficit. -/
theorem triple_extraction (π : H →+ ZMod m) (onto : Function.Surjective π) (T : Finset H)
    (degree : Fintype.card π.ker=3) :
    let k : ℝ := T.card
    let p : ℝ := (thickLabels π T).card
    let v : ℝ := (viableRows π T).card
    let w : ℝ := (strictSums (thickLabels π T)).card
    0 ≤ k-2*p ∧ (k-2*p)^2 ≤ 2*(k^2-8*v) ∧ 4*(v-w) ≤ (k-2*p)^2 := by
  let a : ℝ := (labelsOfSize π T 1).card
  let b : ℝ := (labelsOfSize π T 2).card
  let c : ℝ := (labelsOfSize π T 3).card
  let v : ℝ := (viableRows π T).card
  obtain ⟨sz,thick⟩ := split_three π onto T degree.le
  have k : (T.card : ℝ) = a+2*b+3*c := by dsimp only [a,b,c]; exact_mod_cast sz
  have p : ((thickLabels π T).card : ℝ) = b+c := by dsimp only [b,c]; exact_mod_cast thick
  have loc := (card_le_card (viable_locations π onto T)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right card_add_le _))
  rw [degree] at loc
  have e : v ≤ a*c + (strictSums (thickLabels π T)).card := by dsimp only [v,a,c]; exact_mod_cast loc
  have paid := triple_slot_bound π onto T degree
  change 8*v+(a-c)^2+4*c^2+4*b*(a+c)+4*(b+c) ≤ _ at paid
  change 0 ≤ (T.card : ℝ)-2*_ ∧ _ ∧ _
  have id : (T.card : ℝ)-2*((thickLabels π T).card : ℝ)=a+c := by rw [k,p]; ring
  rw [id]
  have an : 0 ≤ a := Nat.cast_nonneg _
  have bn : 0 ≤ b := Nat.cast_nonneg _
  have cn : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨add_nonneg an cn,?_,?_⟩
  · nlinarith [sq_nonneg (a-3*c),mul_nonneg bn (add_nonneg an cn)]
  · nlinarith [sq_nonneg (a-c)]
#print axioms triple_extraction
end Green33RobustKernel
