import Erdos478WeightedAllDenominatorFamily
import Erdos478WeightedFareyGeometry
import Erdos478CompleteRationalWindowImages

/-! # The complete weighted Farey family on an ordinary density-one set of primes -/
namespace Erdos478.WeightedOverlaps
open Finset Real Filter Topology AnchorQuotients RisingOverlaps
open scoped Classical
noncomputable section

theorem regular_share {a b g : ℝ} {p : ℕ} [hp : Fact p.Prime] (good : Regular a b g p)
    (S : Finset (Anchor 1 0 p)) (valid : ∀ A∈S,A.q≤powerWindow a p ∧ A.s+powerWindow b p<p) :
    let h := powerWindow b p
    (S.card:ℝ)*(h+1)-((indices S h).image (fun i => i.factorial%p)).card≤
      (S.card:ℝ)*(h+1)*(3*(p:ℝ)^(2*a-b)+(p:ℝ)^(-g)) := by
  let h := powerWindow b p
  let D := ((indices S h).image (fun i => i.factorial%p)).card
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr hp.out.pos
  have loss := regular_rescaled good S (fun _ => 1) (le_refl h) (fun x m => ⟨(valid x m).1,(valid x m).2,one_ne_zero⟩)
  have card_eq : D=(S.biUnion (fun A => A.scaled h 1)).card := by
    rw [show D=((indices S h).image (fun i => i.factorial%p)).card from rfl,canonical_image_eq,
      card_image_of_injective _ (ZMod.val_injective p)]
  rw [←card_eq,div_eq_mul_inv,←rpow_neg pos.le] at loss
  have cnt := anchor_count S (fun A m => (valid A m).1)
  have q : (powerWindow a p:ℝ)≤(p:ℝ)^a := Nat.floor_le (rpow_nonneg pos.le _)
  have upper : (S.card:ℝ)≤(p:ℝ)^(2*a) := by
    rw [show 2*a=a*2 by ring,rpow_mul pos.le,rpow_two]
    exact (show (S.card:ℝ)≤(powerWindow a p:ℝ)^2 by exact_mod_cast cnt).trans (pow_le_pow_left₀ (by positivity) q 2)
  have length : (p:ℝ)^b≤(h:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have slab : (S.card:ℝ)≤((h:ℝ)+1)*(p:ℝ)^(2*a-b) := upper.trans (by
    calc (p:ℝ)^(2*a)=(p:ℝ)^b*(p:ℝ)^(2*a-b) := by rw [←rpow_add pos]; congr 1;ring
         _≤_ := mul_le_mul_of_nonneg_right length (rpow_nonneg pos.le _))
  have scaled := mul_le_mul_of_nonneg_left slab (Nat.cast_nonneg S.card)
  change (S.card:ℝ)*(h+1)-D≤(S.card:ℝ)*(h+1)*(3*(p:ℝ)^(2*a-b)+(p:ℝ)^(-g))
  nlinarith only [loss,scaled,mul_nonneg (Nat.cast_nonneg S.card) (rpow_nonneg pos.le (-g))]

/-- `Regular` uses one prime-dependent score for every anchor and rescaling. The image in
this statement uses exactly the host's natural-number factorial residues on actual indices. -/
theorem complete_weighted_farey {a b g : ℝ} (ha : 0≤a) (hb : 0≤b) (hg : 0<g) (gap : 2*a<b)
    (exp : 4*a+3*b+2*g<1) :
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => ¬Regular a b g p)).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) ∧ Tendsto (fun p : ℕ => 3*(p:ℝ)^(2*a-b)+(p:ℝ)^(-g)) atTop (𝓝 0) ∧
    ∀ p : ℕ,p.Prime → 4≤p → Regular a b g p →
      let Q := powerWindow a p
      let h := powerWindow b p
      let I := fareyIntervals p Q h
      I⊆Ico 1 p ∧ I.card=(∑ q∈Icc 2 Q,q.totient)*(h+1) ∧
        (I.card:ℝ)-((I.image (fun i => i.factorial%p)).card:ℝ)≤I.card*(3*(p:ℝ)^(2*a-b)+(p:ℝ)^(-g)) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [exceptional_eq] using sparse_density ha hb hg.le exp
  · have decay := (tendsto_rpow_neg_atTop hg).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_def,mul_zero,add_zero] using ((share_decay gap).const_mul 3).add decay
  · intro p prime big good
    let _ : Fact p.Prime := ⟨prime⟩
    obtain ⟨qp,room,dis⟩ := separated_powers ha hb (by linarith) big
    let h := powerWindow b p
    let S := allAnchors qp
    have valid := allAnchors_valid qp room
    have size := full_index_card (h:=h) qp dis
    have loss := regular_share good S valid
    dsimp only
    rw [intervals_eq qp,size]
    refine ⟨indices_sub_host (fun x hx => (valid x hx).2),rfl,?_⟩
    simpa only [S,allAnchors_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using loss

#print axioms regular_share
#print axioms complete_weighted_farey
end
end Erdos478.WeightedOverlaps
