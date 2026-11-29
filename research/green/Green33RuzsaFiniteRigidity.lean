import Green33RuzsaCarrierCounts
import Green33RuzsaCarrierReflection

/-! A finite tradeoff between total size, uncovered targets and labels outside
the union of the Ruzsa graph and any reflection. -/
namespace Green33RuzsaRows
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem self_budget (U : Finset G) : 2*(U+U).card≤U.card^2+U.card := by
  let f : Sym2 G → G := Sym2.lift ⟨(·+·),add_comm⟩
  have sub : U+U⊆U.sym2.image f := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    exact mem_image.mpr ⟨Sym2.mk a b,mk_mem_sym2_iff.mpr ⟨ha,hb⟩,rfl⟩
  have upper := (card_le_card sub).trans card_image_le
  rw [card_sym2,Nat.choose_two_right,Nat.add_sub_cancel] at upper
  nlinarith only [Nat.mul_le_mul_left 2 upper,Nat.div_mul_le_self ((U.card+1)*U.card) 2]

/-- Each sum using at least one outside label uses either one outside and one
inside label, or an unordered pair of outside labels. -/
theorem outsider_budget (A C : Finset G) :
    2*((A\C)+A).card+(A\C).card^2≤2*(A\C).card*A.card+(A\C).card := by
  let U := A\C
  let I := A∩C
  have sub : U+A⊆(U+I)∪(U+U) := by
    rintro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    by_cases h : b∈C
    · exact mem_union_left _ (add_mem_add ha (mem_inter.mpr ⟨hb,h⟩))
    · exact mem_union_right _ (add_mem_add ha (mem_sdiff.mpr ⟨hb,h⟩))
  have card := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (show (U+I).card≤U.card*I.card from card_add_le) _))
  have split : U.card+I.card=A.card := card_sdiff_add_card_inter A C
  change 2*(U+A).card+U.card^2≤2*U.card*A.card+U.card
  rw [←split]
  nlinarith only [card,self_budget U]

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

private theorem single_side (large : 256≤p) (w : Fˣ) (v : F) (A : Finset (Space F)) :
    p^2+(A\carrier w v).card^2*2 ≤ ((A∩base F).card+4)*p+
      4*(univ\(A+A)).card+4*(A\carrier w v).card*A.card+
      2*(A\carrier w v).card+p*(160*p.sqrt+17) := by
  have count := count_rows w v A
  have mass := deleted_rows large w v A
  have budget := outsider_budget A (carrier w v)
  have lower : p≤(A∩base F).card+(deleted w v A).card+4 := by omega
  have atMost : (deleted w v A).card≤p := by
    have h := card_le_univ (deleted w v A)
    rw [ZMod.card_units] at h
    omega
  nlinarith only [Nat.mul_le_mul_right p lower,mass,budget,
    Nat.mul_le_mul_right (160*p.sqrt+17) atMost]

/-- For n labels, u outsiders and h missing sums, the bound is
`(2p+u)p+4u² ≤ (n+10)p+8h+8un+4u+2p(160⌊√p⌋+17)`. -/
theorem finite_rigidity (large : 256≤p) (w : Fˣ) (v : F) (A : Finset (Space F)) :
    let u := (A\carrier w v).card
    let h := (univ\(A+A)).card
    (2*p+u)*p+4*u^2≤(A.card+10)*p+8*h+8*u*A.card+4*u+2*p*(160*p.sqrt+17) := by
  dsimp only
  have pos := single_side large w v A
  have neg := single_side large w v (flip (center w v) A)
  rw [outside_flip,inside_flip,holes_flip,card_flip] at neg
  let B := A∩base F
  let N := A∩reflected w v
  have split := card_union_add_card_inter B N
  have joined : B∪N=A∩carrier w v := by ext;simp [B,N,carrier,and_or_left]
  have twice : (B∩N).card≤2 := by
    apply (card_le_card (t:=base F∩reflected w v) ?_).trans (overlap w v)
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).2,(mem_inter.mp (mem_inter.mp hz).2).2⟩
  rw [joined] at split
  have accounting := card_sdiff_add_card_inter A (carrier w v)
  have both : B.card+N.card+(A\carrier w v).card≤A.card+2 := by omega
  change (A∩base F).card+(A∩reflected w v).card+(A\carrier w v).card≤_ at both
  nlinarith only [pos,neg,Nat.mul_le_mul_right p both]

#print axioms outsider_budget
#print axioms finite_rigidity
end Green33RuzsaRows
