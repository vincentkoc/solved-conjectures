import Erdos478AccidentalQuotientCollisions

/-! # The image size of a union of independently scaled factorial windows -/
namespace Erdos478.AnchorQuotients.Anchor
open Finset
open scoped Classical
variable {ℓ v p : ℕ}

theorem scaled_card_at_good [Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) {Q H : ℕ}
    (good : ¬Hit 1 0 p Q H) (a : Anchor ℓ v p) (q : a.q≤Q) (va : a.s+H<p) {c : ZMod p} (hc : c≠0) :
    (a.scaled H c).card=H+1 := by
  classical
  rw [scaled,card_image_of_injOn,card_range]
  intro i hi j hj eq
  have ib := Nat.le_of_lt_succ (mem_range.mp hi)
  have jb := Nat.le_of_lt_succ (mem_range.mp hj)
  have fac := mul_left_cancel₀ hc eq
  by_contra ne
  have cmp : (((a.s+j).factorial:ℕ):ZMod p)/(a.s+i).factorial=(((a.s+i).factorial:ℕ):ZMod p)/(a.s+i).factorial :=
    congrArg (fun z : ZMod p => z/((a.s+i).factorial:ZMod p)) fac.symm
  have rat := (rational_criterion good q q ib jb ib ib va va).mp cmp
  have same : a.ordered i j=a.ordered i i := by
    by_contra diff
    exact Label.det_ne prime hv diff (Label.rational_iff_det.mp rat)
  exact a.ordered_ne_one ne (by simpa [ordered] using same)

private theorem union_bound {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (F : ι → Finset α) (h : ℕ) (size : ∀ i∈S,(F i).card=h)
    (overlap : ∀ i∈S,∀ j∈S,i≠j → (F i∩F j).card≤1) :
    S.card*h≤(S.biUnion F).card+S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S outside ih =>
    have sz := size a (mem_insert_self ..)
    have rest := ih (fun i hi => size i (mem_insert_of_mem hi)) (fun i hi j hj =>
      overlap i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have split : F a∩S.biUnion F=S.biUnion (fun j => F a∩F j) := by
      ext x
      simp only [mem_inter,mem_biUnion]
      constructor
      · rintro ⟨ha,j,hj,hx⟩
        exact ⟨j,hj,ha,hx⟩
      · rintro ⟨j,hj,ha,hx⟩
        exact ⟨ha,j,hj,hx⟩
    have ov : (F a∩S.biUnion F).card≤S.card := by
      rw [split]
      apply card_biUnion_le.trans
      simpa using sum_le_sum (fun j (hj : j∈S) => overlap a (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun eq => outside (eq ▸ hj)))
    have union := card_union_add_card_inter (F a) (S.biUnion F)
    rw [biUnion_insert,card_insert_of_notMem outside,Nat.choose_succ_succ, Nat.choose_one_right,Nat.succ_mul]
    change S.card*h+h≤(F a∪S.biUnion F).card+(S.card+S.card.choose 2)
    omega

/-- Every independent rescaling obeys the same union bound. Each pair of distinct
anchors can cost at most one common image value. -/
theorem scaled_union_at_good [Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) {Q H : ℕ}
    (good : ¬Hit 1 0 p Q H) (S : Finset (Anchor ℓ v p)) (c : Anchor ℓ v p → ZMod p)
    (proper : ∀ a∈S,a.q≤Q ∧ a.s+H<p ∧ c a≠0) :
    S.card*(H+1)≤(S.biUnion (fun a => a.scaled H (c a))).card+S.card.choose 2 := by
  classical
  apply union_bound
  · intro a m
    obtain ⟨q,va,nz⟩ := proper a m
    exact scaled_card_at_good prime hv good a q va nz
  · intro a ma b mb diff
    obtain ⟨q,va,nz⟩ := proper a ma
    exact intersection_at_good prime hv good q (proper b mb).1 va (proper b mb).2.1 nz (Or.inl diff)

#print axioms scaled_card_at_good
#print axioms scaled_union_at_good
end Erdos478.AnchorQuotients.Anchor
