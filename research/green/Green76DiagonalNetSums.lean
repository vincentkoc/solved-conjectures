import Green76ClippedNetSlabs

/-! Separated diagonal copies preserve strong lower bounds while one
point between copies hits every rectangle meeting both inputs. -/

namespace Green76DiagonalNetSums

open Finset Green76 Green76TranslatedRectangleNets

/-- A finite input with a weighted lower bound and a feasible weak upper bound. -/
def Block (k c n l u : ℕ) : Prop :=
  ∃ A : Finset Point, A.card=n ∧ (∀ B, HitsRichRectangles k A B → l ≤ cost c A B) ∧
    ∃ W : Finset Point, W.card ≤ u ∧ HitsRichRectangles k A W

/-- A strong lower bound persists once an outside point's total cost
is at least that bound. -/
theorem of_strong {k c l u : ℕ} (A : Finset Point) (charge : l ≤ c+1)
    (low : ∀ B ⊆ A, HitsRichRectangles k A B → l ≤ B.card)
    (cheap : ∃ W : Finset Point, W.card ≤ u ∧ HitsRichRectangles k A W) :
    Block k c A.card l u := by
  refine ⟨A,rfl,?_,cheap⟩
  intro B hit
  by_cases sub : B ⊆ A
  · exact (low B sub hit).trans (Nat.le_add_right _ _)
  · obtain ⟨x,hx,out⟩ := Finset.not_subset.mp sub
    have b : 1 ≤ B.card := card_pos.mpr ⟨x,hx⟩
    have e : 1 ≤ (B \ A).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,out⟩⟩
    have paid : c ≤ c*(B \ A).card := by simpa using Nat.mul_le_mul_left c e
    unfold cost
    omega

theorem diagonal_bridge {k : ℕ} {A D L R : Finset Point}
    (left : ∀ x ∈ A, x ≤ 0) (right : ∀ x ∈ D, 0 ≤ x)
    (one : HitsRichRectangles k A L) (two : HitsRichRectangles k D R) :
    HitsRichRectangles k (A ∪ D) (insert 0 (L ∪ R)) := by
  classical
  intro a b rich
  let A' := A.filter fun x => x ∈ Set.Icc a b
  let D' := D.filter fun x => x ∈ Set.Icc a b
  have eq : (A ∪ D).filter (fun x => x ∈ Set.Icc a b) = A' ∪ D' := filter_union _ _ _
  rw [eq] at rich
  by_cases ha : A'.Nonempty
  · by_cases hd : D'.Nonempty
    · obtain ⟨x,hx⟩ := ha
      obtain ⟨z,hz⟩ := hd
      obtain ⟨ax,lo,_⟩ := mem_filter.mp hx
      obtain ⟨dz,_,hi⟩ := mem_filter.mp hz
      exact ⟨0,mem_insert_self _ _,lo.trans (left x ax),(right z dz).trans hi⟩
    · rw [not_nonempty_iff_eq_empty.mp hd,union_empty] at rich
      obtain ⟨x,hx,inR⟩ := one a b rich
      exact ⟨x,mem_insert_of_mem (mem_union_left _ hx),inR⟩
  · rw [not_nonempty_iff_eq_empty.mp ha,empty_union] at rich
    obtain ⟨x,hx,inR⟩ := two a b rich
    exact ⟨x,mem_insert_of_mem (mem_union_right _ hx),inR⟩

theorem radius (A : Finset Point) : ∃ r : ℝ, ∀ x ∈ A, |x.1| ≤ r ∧ |x.2| ≤ r := by
  refine ⟨∑ x ∈ A, (|x.1|+|x.2|),?_⟩
  intro x hx
  have both := single_le_sum (s := A) (f := fun z => |z.1|+|z.2|)
    (fun _ _ => by positivity) hx
  constructor <;> linarith [abs_nonneg x.1,abs_nonneg x.2]

theorem combine {k c n m l s u v : ℕ} (one : Block k c n l u) (two : Block k c m s v) :
    Block k c (n+m) (l+s) (u+v+1) := by
  classical
  obtain ⟨A,ca,loA,W,cw,hitW⟩ := one
  obtain ⟨D,cd,loD,Y,cy,hitY⟩ := two
  obtain ⟨a,ha⟩ := radius A
  obtain ⟨d,hd⟩ := radius D
  let b : Point := (-a-1,-a-1)
  let e : Point := (d+1,d+1)
  let L := shift b A
  let R := shift e D
  have left (x) (hx : x ∈ L) : x ≤ ((-1,-1) : Point) := by
    obtain ⟨z,hz,rfl⟩ := mem_shift.mp hx
    have lim := ha z hz
    change z.1+(-a-1) ≤ -1 ∧ z.2+(-a-1) ≤ -1
    constructor <;> linarith [(abs_le.mp lim.1).2,(abs_le.mp lim.2).2]
  have right (x) (hx : x ∈ R) : ((1,1) : Point) ≤ x := by
    obtain ⟨z,hz,rfl⟩ := mem_shift.mp hx
    have lim := hd z hz
    change 1 ≤ z.1+(d+1) ∧ 1 ≤ z.2+(d+1)
    constructor <;> linarith [(abs_le.mp lim.1).1,(abs_le.mp lim.2).1]
  have neg (x) (hx : x ∈ L) : x.1 ≤ -1 := (left x hx).1
  have pos (x) (hx : x ∈ R) : 1 ≤ x.1 := (right x hx).1
  have bad (x) (hx : x ∈ L) (hz : x ∈ R) : False := by
    have h₁ : x.1 ≤ -1 := neg x hx
    have h₂ : 1 ≤ x.1 := pos x hz
    linarith
  refine ⟨L ∪ R,?_,?_,?_⟩
  · rw [card_union_of_disjoint (disjoint_left.mpr (fun {x} hx hz => bad x hx hz)),card_shift,card_shift,ca,cd]
  · intro B hit
    have low := lower_shift b loA _ (Green76ClippedNetSlabs.negative subset_union_left neg hit)
    have high := lower_shift e loD _ (Green76ClippedNetSlabs.positive subset_union_right pos hit)
    exact (Nat.add_le_add low high).trans_eq (Green76ClippedNetSlabs.split c L R B neg pos)
  · refine ⟨insert 0 (shift b W ∪ shift e Y),?_,?_⟩
    · have cards := card_union_le (shift b W) (shift e Y)
      rw [card_shift,card_shift] at cards
      exact (card_insert_le _ _).trans (by omega)
    · apply diagonal_bridge _ _ (uniform b hitW) (uniform e hitY)
      · exact fun x hx => (left x hx).trans (by constructor <;> norm_num)
      · exact fun x hx => (show (0:Point) ≤ (1,1) by constructor <;> norm_num).trans (right x hx)

end Green76DiagonalNetSums

#print axioms Green76DiagonalNetSums.Block
#print axioms Green76DiagonalNetSums.of_strong
#print axioms Green76DiagonalNetSums.diagonal_bridge
#print axioms Green76DiagonalNetSums.radius
#print axioms Green76DiagonalNetSums.combine
