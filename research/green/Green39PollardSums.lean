import Green39PartialTranslate

/-!
# Pollard's popular-sums inequality in a prime cyclic group

The transform induction is Pollard's argument (J. London Math. Soc. 8 (1974), 460–462).
-/

open Finset Green39TruncatedConvolution
open scoped Pointwise

namespace Green39PollardSums

private theorem split_cost {a b u c x y t : ℕ} (hx : x+c=a) (hy : y+c=b)
    (hu : c+u=a+b) (ct : c<t) (tb : t≤b) :
    t*(a+b-t) = u*c + (t-c)*(x+y-(t-c)) := by
  have ht : t≤a+b := by omega
  have hc : c≤t := by omega
  have hxy : t-c≤x+y := by omega
  zify [ht, hc, hxy] at *
  nlinarith [congrArg (fun v : ℤ => v*t) hx, congrArg (fun v : ℤ => v*t) hy,
    congrArg (fun v : ℤ => v*c) hu, congrArg (fun v : ℤ => v*c) hx,
    congrArg (fun v : ℤ => v*c) hy]

private theorem unsaturated {p : ℕ} (hp : p.Prime) [NeZero p] (n : ℕ)
    (A B : Finset (ZMod p)) (t : ℕ) (bn : B.card=n) (tp : 0<t) (tb : t≤B.card)
    (ba : B.card≤A.card) (fit : A.card+B.card≤p+t) :
    t*(A.card+B.card-t) ≤ mass t A B := by
  induction n using Nat.strong_induction_on generalizing A B t with
  | h n ih =>
    by_cases same : t=B.card
    · subst t
      have h : mass B.card A B = A.card*B.card := by
        simpa only [mass, min_eq_right (addConvolution_le_card_right ..)] using total A B
      rw [h, Nat.add_sub_cancel]; exact (Nat.mul_comm ..).le
    have ap : A.Nonempty := card_pos.mp (by omega)
    have small : A.card<p := by omega
    obtain ⟨e, cp, cb⟩ := Green39PartialTranslate.exists_partial hp A B ap small (by omega)
    let D := e +ᵥ B
    let C := A ∩ D
    let U := A ∪ D
    let X := A \ D
    let Y := D \ A
    have db : D.card=B.card := card_vadd_finset _ _
    have cpos : 0<C.card := cp
    have clt : C.card<B.card := cb
    have uc : C.card+U.card=A.card+B.card := (card_inter_add_card_union A D).trans (by rw [db])
    have xc : X.card+C.card=A.card := card_sdiff_add_card_inter A D
    have yc : Y.card+C.card=B.card := by
      dsimp [Y, C]; rw [inter_comm, card_sdiff_add_card_inter, db]
    have cu : C.card≤U.card := card_le_card (inter_subset_left.trans subset_union_left)
    rw [← translate t A B e]
    change t*(A.card+B.card-t) ≤ mass t A D
    by_cases ct : t ≤ C.card
    · have h := ih C.card (by omega) U C t rfl tp ct cu (by omega)
      have sum_eq : U.card+C.card=A.card+B.card := by omega
      rw [sum_eq] at h
      refine h.trans (sum_le_sum fun z _ => ?_)
      apply min_le_min_left
      rw [transform A D z]
      exact Nat.le_add_right _ _
    · have h := ih Y.card (by omega) X Y (t-C.card) rfl (by omega) (by omega) (by omega) (by omega)
      rw [split_cost xc yc uc (by omega) tb, ← total U C]
      refine (Nat.add_le_add_left h _).trans ?_
      unfold mass
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro z _
      have cv : U.addConvolution C z ≤ C.card := addConvolution_le_card_right
      rw [transform A D z]
      change U.addConvolution C z + min (t-C.card) (X.addConvolution Y z) ≤
        min t (U.addConvolution C z + X.addConvolution Y z)
      omega

/-- Pollard's bound for all positive caps up to the smaller set size. -/
theorem pollard {p : ℕ} [NeZero p] (hp : p.Prime) (A B : Finset (ZMod p)) {t : ℕ}
    (tp : 0<t) (ta : t≤A.card) (tb : t≤B.card) :
    t * min p (A.card+B.card-t) ≤ mass t A B := by
  by_cases fit : A.card+B.card ≤ p+t
  · rw [min_eq_right (by omega)]
    by_cases ba : B.card≤A.card
    · exact unsaturated hp B.card A B t rfl tp tb ba fit
    · have q := unsaturated hp A.card B A t rfl tp ta (by omega) (by omega)
      simpa only [add_comm B.card A.card, mass, comm B A] using q
  · rw [min_eq_left (by omega)]
    have full (z : ZMod p) : t ≤ A.addConvolution B z := by
      rw [← card_inter_vadd_neg]
      have h := card_inter_add_card_union A (z +ᵥ (-B))
      have j := card_le_univ (A ∪ (z +ᵥ (-B)))
      simp only [card_vadd_finset, card_neg] at h
      rw [ZMod.card] at j
      omega
    simp only [mass, min_eq_left (full _), sum_const, card_univ, ZMod.card, smul_eq_mul]
    exact (Nat.mul_comm ..).le

#print axioms pollard

end Green39PollardSums
