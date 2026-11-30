import Green51DeficientMassPartition
import Green51NearTilingFractions

/-! # Uniform fixed-size menu estimates for a selected set of multiplicities -/

open scoped Pointwise

open Finset Real Green51EmptyBinFrontier Green51NearTilingMenus Green51ExactTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

theorem family_card (menu : Finset (Finset G)) {a b : ℕ} (ap : 0<a) (ord : Fintype.card G=b*a)
    (shape : ∀ A∈menu,A.card=a) {t η : ℝ} (tp : 0<t) (tu : t≤1) (ep : 0<η) (S : Finset ℕ) :
    ((families menu b (share t) S (event_mass t S-η)).card:ℝ)≤
      menu.card*((a:ℝ)*exp (1-cost t-2*η^2))^b := by
  let v := event_mass t S-η
  have events := event_bounds tp S
  have gain := rate_gain tp tu events.1 events.2 ep
  have yp := (penalty_range tp tu).1
  have pos : 0<event_factor t (4*η) (event_mass t S) v := by
    unfold event_factor;positivity [adjustment_positive (4*η) _ events.1 events.2]
  have union : ((families menu b (share t) S v).card:ℝ)≤∑ A∈menu,((flagged A b (share t) S v).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  apply union.trans
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro A am
  have sz := shape A am
  have h := single_count A (card_pos.mp (sz ▸ ap)) (show Fintype.card G=b*A.card by rw [sz,ord])
    tp tu (show 0<4*η by positivity) S v
  rw [sz] at h
  exact h.trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) pos.le) (mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg _)) b)

theorem conditioning_identity (menu : Finset (Finset G)) {b : ℕ} (fit : b≤Fintype.card G) (δ : ℝ) (S : Finset ℕ) (v : ℝ) :
    distinct_draw (Fintype.card G) b*bad_fraction menu b δ S v=
    ((families menu b δ S v).card:ℝ)*b.factorial/(Fintype.card G:ℝ)^b := by
  have pos : (0:ℝ)<(Fintype.card G).choose b := by exact_mod_cast Nat.choose_pos fit
  unfold distinct_draw bad_fraction
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp <;> ring

theorem finite_deviation (menu : Finset (Finset G)) {a b : ℕ} (ap : 0<a) (bp : 0<b)
    (ord : Fintype.card G=b*a) (shape : ∀ A∈menu,A.card=a)
    {t η : ℝ} (tp : 0<t) (tu : t≤1) (ep : 0<η) (S : Finset ℕ) :
    distinct_draw (Fintype.card G) b*bad_fraction menu b (share t) S (event_mass t S-η)≤
      menu.card*hit_rate b*exp (b*(1-cost t-2*η^2)) := by
  rw [conditioning_identity menu (ord ▸ Nat.le_mul_of_pos_right b ap) _ S _,ord,exp_nat_mul]
  have cap := family_card menu ap ord shape tp tu ep S
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cap (by positivity)) (by positivity)).trans_eq
  unfold hit_rate
  push_cast
  rw [mul_pow,mul_pow]
  field_simp <;> ring

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.family_card
#print axioms Green51NearCoverRigidity.conditioning_identity
#print axioms Green51NearCoverRigidity.finite_deviation
