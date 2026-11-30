import Green76DiagonalNetSums

/-! A horizontal chain supplies every remainder cardinality at half cost. -/

namespace Green76RectangleNetRemainders

open Finset Green76 Green76TranslatedRectangleNets Green76DiagonalNetSums

def point (j : ℕ) : Point := ((j:ℝ),0)

theorem inj : Function.Injective point := by
  intro i j h
  exact Nat.cast_injective (congrArg Prod.fst h)

theorem chain {k : ℕ} (hk : 2 ≤ k) (c n : ℕ) : Block k c n 0 (n/2) := by
  classical
  let A := (range n).image point
  let W := (range (n/2)).image fun j => point (2*j+1)
  refine ⟨A,by simp [A,card_image_of_injective _ inj],fun _ _ => Nat.zero_le _,W,
    (card_image_le).trans_eq (card_range _),?_⟩
  intro a b rich
  let I := (range n).filter fun j => point j ∈ Set.Icc a b
  have eq : A.filter (fun x => x ∈ Set.Icc a b) = I.image point := by
    ext z
    simp only [A,I,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨x,h,rfl⟩,inside⟩
      exact ⟨x,⟨h,inside⟩,rfl⟩
    · rintro ⟨x,⟨h,inside⟩,rfl⟩
      exact ⟨⟨x,h,rfl⟩,inside⟩
  rw [eq,card_image_of_injective _ inj] at rich
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (hk.trans rich)
  have middle {u v : ℕ} (lt : u < v) (hu : u ∈ I) (hv : v ∈ I) :
      ∃ x ∈ W, x ∈ Set.Icc a b := by
    obtain ⟨un,lo,_⟩ := mem_filter.mp hu
    obtain ⟨vn,_,up⟩ := mem_filter.mp hv
    have vlt := mem_range.mp vn
    have h₁ : u ≤ 2*(u/2)+1 := by omega
    have h₂ : 2*(u/2)+1 ≤ v := by omega
    have mono {i j : ℕ} (h : i ≤ j) : point i ≤ point j :=
      ⟨Nat.cast_le.mpr h,le_rfl⟩
    exact ⟨_,mem_image.mpr ⟨u/2,mem_range.mpr (by omega),rfl⟩,
      lo.trans (mono h₁),(mono h₂).trans up⟩
  rcases lt_or_gt_of_ne ne with st|ts
  · exact middle st hi hj
  · exact middle ts hj hi

end Green76RectangleNetRemainders

#print axioms Green76RectangleNetRemainders.point
#print axioms Green76RectangleNetRemainders.inj
#print axioms Green76RectangleNetRemainders.chain
