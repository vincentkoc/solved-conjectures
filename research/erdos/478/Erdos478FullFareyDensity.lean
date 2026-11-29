import Erdos478AllFareyAnchors

/-! # Uniform ordinary prime-density bounds for all reduced rational starts -/
namespace Erdos478.RisingOverlaps
open Finset AnchorQuotients Real Filter Topology
open scoped Classical
noncomputable section

def Generic (a b : ℝ) (p : ℕ) := ¬Hit 1 0 p (powerWindow a p) (powerWindow b p)

theorem generic_count {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (pos : 0<4*a+5*b) (exp : 4*a+5*b<1)
    {X : ℕ} (hx : 2≤X) : (((Nat.primesLE X).filter (fun p => ¬Generic a b p)).card:ℝ)≤
      (1+54/(4*a+5*b))*(X:ℝ)^(4*a+5*b)+1 := by
  simpa only [Generic,not_not,exceptional] using power_exception_count ha hb pos exp hx

theorem generic_density {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (exp : 4*a+5*b<1) :
    Tendsto (fun X : ℕ => (((Nat.primesLE X).filter (fun p => ¬Generic a b p)).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by simpa only [Generic,not_not,exceptional] using power_density ha hb exp

theorem power_room {a b : ℝ} (hb : 0≤b) (exp : 4*a+5*b<1) {p : ℕ} (prime : p.Prime) :
    powerWindow a p<p ∧ powerWindow a p*powerWindow b p<p := by
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr prime.pos
  have one : (1:ℝ)<p := Nat.one_lt_cast.mpr prime.one_lt
  have q : (powerWindow a p:ℝ)≤(p:ℝ)^a := Nat.floor_le (rpow_nonneg pos.le _)
  have h : (powerWindow b p:ℝ)≤(p:ℝ)^b := Nat.floor_le (rpow_nonneg pos.le _)
  have Q := q.trans_lt ((rpow_lt_rpow_of_exponent_lt one (by linarith : a<1)).trans_eq (rpow_one _))
  have bound := mul_le_mul q h (Nat.cast_nonneg _) (rpow_nonneg pos.le _)
  rw [←rpow_add pos] at bound
  have room := bound.trans_lt ((rpow_lt_rpow_of_exponent_lt one (by linarith : a+b<1)).trans_eq (rpow_one _))
  exact ⟨by exact_mod_cast Q,by exact_mod_cast room⟩

theorem missing_share {p : ℕ} [hp : Fact p.Prime] {a b : ℝ} (good : Generic a b p)
    (S : Finset (Anchor 1 0 p)) (valid : ∀ A∈S,A.q≤powerWindow a p ∧ A.s+powerWindow b p<p) :
    let h := powerWindow b p
    (S.card:ℝ)*(h+1)-((indices S h).image (fun i => i.factorial%p)).card≤
      (S.card:ℝ)*(h+1)*(p:ℝ)^(2*a-b) := by
  let h := powerWindow b p
  let D := ((indices S h).image (fun i => i.factorial%p)).card
  have loss := (canonical_mixed_family good (le_refl h) S valid).2
  change S.card*h≤D+2*S.card.choose 2 at loss
  rw [Nat.choose_two_right] at loss
  have deficit : S.card*(h+1)≤D+S.card^2 := by
    cases eq : S.card with
    | zero => simp
    | succ m =>
      rw [eq,Nat.succ_sub_one] at loss
      rw [Nat.mul_add_one]
      have hdiv := Nat.mul_div_le ((m+1)*m) 2
      nlinarith
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr hp.out.pos
  have cnt := anchor_count S (fun A m => (valid A m).1)
  have q : (powerWindow a p:ℝ)≤(p:ℝ)^a := Nat.floor_le (rpow_nonneg pos.le _)
  have upper : (S.card:ℝ)≤(p:ℝ)^(2*a) := by
    rw [show 2*a=a*2 by ring,rpow_mul pos.le,rpow_two]
    exact (show (S.card:ℝ)≤(powerWindow a p:ℝ)^2 by exact_mod_cast cnt).trans (pow_le_pow_left₀ (by positivity) q 2)
  have length : (p:ℝ)^b≤(h:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have slab : (S.card:ℝ)≤((h:ℝ)+1)*(p:ℝ)^(2*a-b) := upper.trans (by
    calc (p:ℝ)^(2*a)=(p:ℝ)^b*(p:ℝ)^(2*a-b) := by rw [←rpow_add pos]; congr 1;ring
         _≤_ := mul_le_mul_of_nonneg_right length (rpow_nonneg pos.le _))
  have natbound : (S.card:ℝ)*(h+1)≤(D:ℝ)+(S.card:ℝ)^2 := by exact_mod_cast deficit
  have scaled := mul_le_mul_of_nonneg_left slab (Nat.cast_nonneg S.card)
  change (S.card:ℝ)*(h+1)-D≤(S.card:ℝ)*(h+1)*(p:ℝ)^(2*a-b)
  linarith only [scaled,natbound]

theorem all_farey_share {a b : ℝ} (hb : 0≤b) (exp : 4*a+5*b<1) {p : ℕ}
    [hp : Fact p.Prime] (good : Generic a b p) :
    let Q := powerWindow a p
    let h := powerWindow b p
    let S := allAnchors (power_room hb exp hp.out).1
    let M : ℕ := ∑ q∈Icc 2 Q,q.totient
    (M:ℝ)*(h+1)-((indices S h).image (fun i => i.factorial%p)).card≤(M:ℝ)*(h+1)*(p:ℝ)^(2*a-b) := by
  obtain ⟨qp,room⟩ := power_room hb exp hp.out
  simpa only [←allAnchors_card qp] using missing_share good (allAnchors qp) (allAnchors_valid qp room)

theorem share_decay {a b : ℝ} (gap : 2*a<b) : Tendsto (fun p : ℕ => (p:ℝ)^(2*a-b)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,neg_sub] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr gap)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

#print axioms generic_density
#print axioms generic_count
#print axioms all_farey_share
#print axioms share_decay
end
end Erdos478.RisingOverlaps
