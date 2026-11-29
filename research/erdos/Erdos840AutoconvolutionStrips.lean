import Mathlib

/-! Ordered pairs with sum in a real window in terms of the unordered sum deficit. -/
namespace Erdos840Green35
open Finset
open scoped Pointwise

private def pairSum : Sym2 ℕ → ℕ := Sym2.lift ⟨(·+·),add_comm⟩

private theorem range_sum (A : Finset ℕ) : A.sym2.image pairSum=A+A := by
  ext s
  constructor
  · rintro h
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mk_mem_sym2_iff.mp hp
    exact add_mem_add hx hy
  · intro h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
    exact mem_image.mpr ⟨Sym2.mk x y,mk_mem_sym2_iff.mpr ⟨hx,hy⟩,rfl⟩

/-- A set of allowed sums receives at most two ordered pairs per allowed
site plus twice the total unordered deficit, with diagonals counted once. -/
theorem local_pair_bound (A T : Finset ℕ) :
    ((A×ˢA).filter (fun p => p.1+p.2∈T)).card ≤
      2*(T.card+((A.card+1).choose 2-(A+A).card)) := by
  classical
  let P := (A×ˢA).filter (fun p => p.1+p.2∈T)
  let U := A.sym2.filter (fun q => pairSum q∈T)
  have cnt : P.card ≤  U.card*2 := by
    let f (p : ℕ×ℕ) := Sym2.mk p.1 p.2
    have maps (p : ℕ×ℕ) (hp : p∈P) : f p∈U := by
      obtain ⟨hab,hs⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr (mem_product.mp hab),hs⟩
    have each (q : Sym2 ℕ) (_ : q∈U) : (P.filter (fun p => f p=q)).card ≤ 2 := by
      obtain ⟨x,y⟩ := q
      have sub : P.filter (fun p => f p=Sym2.mk x y) ⊆ {(x,y),(y,x)} := by
        intro p hp
        rcases (Sym2.mk_eq_mk_iff (p:=p) (q:=(x,y))).mp (mem_filter.mp hp).2 with he|he <;> simp [he]
      exact (card_le_card sub).trans card_le_two
    calc
      _ = ∑ q∈U,(P.filter (fun p => f p=q)).card := card_eq_sum_card_fiberwise maps
      _ ≤  ∑ _q∈U,2 := sum_le_sum each
      _ = _ := by simp [mul_comm]
  have miss : (A+A)\T ⊆ (A.sym2\U).image pairSum := by
    intro z hz
    obtain ⟨hs,hT⟩ := mem_sdiff.mp hz
    rw [←range_sum] at hs
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨q,mem_sdiff.mpr ⟨hq,fun h => hT (mem_filter.mp h).2⟩,rfl⟩
  have mc := (card_le_card miss).trans card_image_le
  have subU : U⊆A.sym2 := filter_subset _ _
  rw [card_sdiff_of_subset subU,card_sym2] at mc
  have cut := card_sdiff_add_card_inter (A+A) T
  have it := card_le_card (inter_subset_right : (A+A)∩T⊆T)
  have bound : (A+A).card ≤ (A.card+1).choose 2 := by
    simpa only [range_sum,card_sym2] using (card_image_le (f:=pairSum) (s:=A.sym2))
  have cu := card_le_card subU
  rw [card_sym2] at cu
  change P.card ≤  _
  omega

/-- An interval of real length `h` with one open endpoint catches at most
`h` different natural numbers. -/
theorem strip_card (S : Finset ℕ) (y : ℝ) (h : ℕ) :
    (S.filter (fun (s : ℕ) => y-h < (s:ℝ) ∧ (s:ℝ) ≤ y)).card ≤ h := by
  classical
  let T := S.filter (fun (s : ℕ) => y-h < (s:ℝ) ∧ (s:ℝ) ≤ y)
  change T.card ≤ h
  rcases T.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  let a := T.min' ne
  have ha := (mem_filter.mp (T.min'_mem ne)).2
  have sub : T⊆Ico a (a+h) := by
    intro s hs
    have b := (mem_filter.mp hs).2
    have al : a ≤ s := T.min'_le s hs
    have upper : (s:ℝ)<(a:ℝ)+h := by dsimp [a];linarith
    exact mem_Ico.mpr ⟨al,by exact_mod_cast upper⟩
  exact (card_le_card sub).trans_eq (by simp)

/-- Ordered sums in a half-open window, counting the actual concentrated
multiplicities through their total deficit. -/
theorem strip_pairs (A : Finset ℕ) (y : ℝ) (h : ℕ) :
    ((A×ˢA).filter (fun p => y-h < ((p.1+p.2:ℕ):ℝ) ∧ ((p.1+p.2:ℕ):ℝ) ≤ y)).card  ≤
      2*(h+((A.card+1).choose 2-(A+A).card)) := by
  let T := (A+A).filter (fun (s : ℕ) => y-h<(s:ℝ) ∧ (s:ℝ) ≤ y)
  have eq : (A×ˢA).filter (fun p => y-h < ((p.1+p.2:ℕ):ℝ) ∧ ((p.1+p.2:ℕ):ℝ) ≤ y)=
      (A×ˢA).filter (fun p => p.1+p.2∈T) := by
    ext p
    simp only [mem_filter,T]
    constructor
    · intro h
      exact ⟨h.1,add_mem_add (mem_product.mp h.1).1 (mem_product.mp h.1).2,h.2⟩
    · exact fun h => ⟨h.1,h.2.2⟩
  rw [eq]
  exact (local_pair_bound A T).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (strip_card ..) _))

#print axioms local_pair_bound
#print axioms strip_card
#print axioms strip_pairs
end Erdos840Green35
