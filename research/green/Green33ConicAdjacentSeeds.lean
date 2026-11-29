import Green33UnorderedDirectionLoss
import Green33GeneralConicClassification
import Green33ParabolicDirectionLabels
import Green33EllipseOutlierBudget

/-! Conversion of an arbitrary affine conic in a prime plane into an explicit
adjacent-order strict cyclic seed, with the two-line alternative. -/

open Finset Green33ApproximateCovers Green33Hyperbola Green33NormOne
open scoped Classical

namespace Green33AffineSecants

/-- A cyclic seed of size k with at most d missing strict sums at one of the
orders p−1, p, p+1, where N=p−1. -/
def AdjacentSeed (N : ℕ+) (k d : ℕ) : Prop :=
  ∃ M : ℕ+, (M.val=N.val ∨ M.val=N.val+1 ∨ M.val=N.val+2) ∧
    ∃ A : Finset (ZMod M), A.card=k ∧ (strictSums A)ᶜ.card≤d

variable (N : ℕ+) [Fact (N.val+1).Prime]
local notation "F" => PrimeField N

noncomputable section
local instance : DecidableEq F := Classical.decEq _

theorem model_seed (odd : (2:F)≠0) {C : F×F → Prop} (normal : Model C)
    (S : Finset (F×F)) (oncurve : ∀ a∈S, C a) :
    4*(directions S).card ≤ S.card^2+8 ∨ AdjacentSeed N S.card (directions S)ᶜ.card := by
  classical
  have card (M : Frame F) : (S.image M.act).card=S.card := card_image_of_injective _ M.injective
  have holes (M : Frame F) : (directions (S.image M.act))ᶜ.card=(directions S)ᶜ.card := by
    rw [card_compl,card_compl,M.direction_card]
  have image_mem (M : Frame F) {p : F×F → Prop} (h : ∀ z, C z → p (M.act z)) :
      ∀ z∈S.image M.act,p z := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact h z (oncurve z hz)
  cases normal with
  | lines M L K h =>
    left
    simpa only [M.direction_card,card] using two_lines L K (image_mem M h)
  | parabola M h =>
    right
    let p : ℕ+ := ⟨N.val+1,by omega⟩
    obtain ⟨A,sz,loss⟩ := parabola_budget (S.image M.act) (image_mem M h)
    refine ⟨p,Or.inr (Or.inl rfl),A,sz.trans (card M),?_⟩
    have bound := loss.trans_eq (holes M)
    have dec : ZMod.decidableEq (N.val+1) = (fun a b : F => Classical.propDecidable (a=b)) := Subsingleton.elim ..
    simp only [card_compl] at bound ⊢
    rw [← dec] at bound
    exact bound
  | hyperbola M h =>
    right
    let P := S.image M.act
    have off : outliers P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact (mem_filter.mp ha).2 (image_mem M (p:=fun z => z.1*z.2=1) h a (mem_filter.mp ha).1)
    obtain ⟨sz,loss⟩ := cyclic_part_budget N P
    simp only [off,card_empty,zero_mul,add_zero] at sz loss
    exact ⟨N,Or.inl rfl,cyclicPart N P,sz.trans (card M),loss.trans
      ((missing_split_le P).trans_eq (holes M))⟩
  | ellipse M D ns h =>
    right
    let _ : Fact (∀ r : F, r^2≠D+0*r) := ⟨by simpa only [zero_mul,add_zero] using ns⟩
    let m : ℕ+ := ⟨N.val+2,by omega⟩
    have msize : m.val=Fintype.card F+1 := by rw [ZMod.card];rfl
    let P := S.image M.act
    have off : P.filter (fun z => z.1^2-D*z.2^2≠1)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (mem_filter.mp hz).2 (image_mem M (p:=fun z => z.1^2-D*z.2^2=1) h z (mem_filter.mp hz).1)
    obtain ⟨A,sz,loss⟩ := ellipse_budget D odd msize P
    simp only [off,card_empty,zero_mul,add_zero] at sz loss
    exact ⟨m,Or.inr (Or.inr rfl),A,sz.trans (card M),loss.trans_eq (holes M)⟩

noncomputable def Equation.outside (Q : Equation F) (P : Finset (F×F)) :=
  P.filter (fun v => Q.eval v≠0)

/-- With t of k points on the conic and d missing projective directions, the loss
is bounded by d plus the number of unordered pairs meeting the complement. -/
theorem conic_alternative (odd : (2:F)≠0) (Q : Equation F) (hq : Q.Nonzero) (P : Finset (F×F)) :
    let r := (Q.outside N P).card
    let e := (directions P)ᶜ.card+(P.card.choose 2-(P.card-r).choose 2)
    4*(N.val+2)≤(P.card-r)^2+8+4*e ∨ AdjacentSeed N (P.card-r) e := by
  classical
  let S := P.filter (fun v => Q.eval v=0)
  have parts := card_filter_add_card_filter_not (s:=P) (p:=fun v => Q.eval v=0)
  change S.card+(Q.outside N P).card=P.card at parts
  have size : P.card-(Q.outside N P).card=S.card := by omega
  dsimp only
  rw [size]
  have loss : (directions S)ᶜ.card ≤ (directions P)ᶜ.card+(P.card.choose 2-S.card.choose 2) := unordered_deletion (filter_subset _ _ : S⊆P)
  rcases model_seed N odd (classify odd Q hq) S (fun _ h => (mem_filter.mp h).2) with thin | seed
  · left
    have total := card_compl_add_card (directions S)
    rw [Fintype.card_option,ZMod.card] at total
    omega
  · right
    obtain ⟨m,hm,A,sz,le⟩ := seed
    exact ⟨m,hm,A,sz,le.trans loss⟩

end

end Green33AffineSecants

#print axioms Green33AffineSecants.model_seed
#print axioms Green33AffineSecants.conic_alternative
