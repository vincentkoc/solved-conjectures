import Green39PeriodicCoverQuotients
import Green39NetCoverProbability

/-! # A fixed union of cosets tested only once in each quotient fibre -/

open Finset Real Green39ExpansionQuotients Green39PeriodicCoverQuotients Green39FullCoverPeriods
open Green39NetCoverProbability Green39IndependentSliceProbability Green39TypicalDifferenceSet Green39CatalogueTails
open scoped Classical Pointwise

namespace Green39FixedCosetCoverage

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem quotient_tail (H : AddSubgroup G) (W : Finset (G ⧸ H)) {a : ℕ} (fit : a≤Fintype.card G) :
    chance (fun A => A+lift H W≠univ) a ≤ (Fintype.card (G ⧸ H):ℝ)*
      exp (-(((lift H W).card:ℝ)*a)/Fintype.card G) := by
  classical
  let φ := QuotientAddGroup.mk' H
  choose rep right using QuotientAddGroup.mk'_surjective H
  let Q := fun (q : G ⧸ H) (A : Finset G) => rep q∉A+lift H W
  have sub : chance (fun A => A+lift H W≠univ) a ≤ chance (fun A => ∃ q∈univ,Q q A) a := by
    apply chance_mono
    intro A bad
    by_contra! all
    apply bad
    apply (lift_cover H A W).mpr
    apply eq_univ_of_forall
    intro q
    have hit : rep q∈A+lift H W := by simpa [Q] using all q (mem_univ _)
    obtain ⟨x,hx,t,ht,eq⟩ := mem_add.mp hit
    refine mem_add.mpr ⟨φ x,mem_image_of_mem _ hx,φ t,(mem_lift ..).mp ht,?_⟩
    exact ((map_add φ x t).symm.trans (congrArg φ eq)).trans (right q)
  apply sub.trans ((chance_catalogue univ Q a).trans ?_)
  calc
    _ ≤ ∑ _q : G ⧸ H, exp (-(((lift H W).card:ℝ)*a)/Fintype.card G) := sum_le_sum fun q _ => miss (rep q) _ fit
    _ = _ := by simp

theorem rounded (H : AddSubgroup G) {L a : ℕ} (budget : L≤Fintype.card G) (fit : a≤Fintype.card G) :
    ∃ T : Finset G,L≤T.card ∧ T.card<L+Nat.card H ∧ H≤periods T ∧
      chance (fun A => A+T≠univ) a ≤ (Fintype.card (G ⧸ H):ℝ)*exp (-(L*a:ℝ)/Fintype.card G) := by
  classical
  let h := Nat.card H
  have hp : 0<h := Nat.card_pos
  have dims : Fintype.card G = h*Fintype.card (G ⧸ H) := by
    simpa [h,Nat.card_eq_fintype_card,Nat.mul_comm] using H.card_eq_card_quotient_mul_card_addSubgroup
  let w := L ⌈/⌉ h
  have enough : w≤Fintype.card (G ⧸ H) := (ceilDiv_le_iff_le_mul hp).mpr (budget.trans_eq dims)
  obtain ⟨W,_,sz⟩ := exists_subset_card_eq (show w≤(univ : Finset (G ⧸ H)).card by simpa using enough)
  have low : L≤h*w := (ceilDiv_le_iff_le_mul hp).mp le_rfl
  have high : h*w<L+h := by
    dsimp [w]
    rw [Nat.ceilDiv_eq_add_pred_div,Nat.mul_comm h]
    have bound := Nat.div_mul_le_self (L+h-1) h
    omega
  have card : (lift H W).card=h*w := by rw [lift_card,sz]
  refine ⟨lift H W,card ▸ low,card ▸ high,periods_lift H W,(quotient_tail H W fit).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply neg_le_neg
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (low.trans_eq card.symm)) (by positivity)

#print axioms quotient_tail
#print axioms rounded

end Green39FixedCosetCoverage
