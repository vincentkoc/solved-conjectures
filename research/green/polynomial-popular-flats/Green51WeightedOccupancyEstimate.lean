import Green51WeightedEdgeBlocks
import Green51CosetOccupancyEstimate
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A moment bound for the total weight of local derivative matches -/

open scoped Pointwise

open Finset Green51RectangularGraphFlats
namespace Green51PolynomialPopularFlats
open scoped Classical
variable {I H Y : Type*} [Fintype I] [Fintype H] [AddCommGroup H] [Module (ZMod 2) H] [DecidableEq H]
    [Fintype Y] [AddCommGroup Y] [DecidableEq Y]

noncomputable def heavy_fraction (I : Type*) [Fintype I] (T : Finset (H×Y)) (v : ℕ) : ℝ :=
  ((heavy_blocks I (trials T) v).card:ℝ)/((Fintype.card Y:ℝ)^Fintype.card H)^Fintype.card I

theorem exp_budget (u : ℕ) : Real.exp (2*(u:ℝ))≤(2:ℝ)^(4*u) := by
  rw [show 2*(u:ℝ)=((2*u:ℕ):ℝ)*1 by push_cast;ring,Real.exp_nat_mul]
  have p : Real.exp 1≤(2:ℝ)^2 := by linarith [Real.exp_one_lt_three]
  have bound := pow_le_pow_left₀ (Real.exp_pos 1).le p (2*u)
  simpa only [←pow_mul,show 2*(2*u)=4*u by ring] using bound

set_option maxHeartbeats 600000 in
theorem heavy_tail (T : Finset (H×Y)) (v r t : ℕ) (rp : 0<r) (nz : ∀ w∈T, w.1≠0)
    (room : 4*r^2*t≤v) (sizes : Fintype.card I*Fintype.card H≤2*Fintype.card Y) :
    let M : ℝ := Fintype.card I
    let a : ℝ := (Fintype.card H:ℝ)*T.card/Fintype.card Y
    heavy_fraction I T v≤M*a^r+(2:ℝ)^(4*T.card)/2^t := by
  classical
  let C := trials T
  let B := busy_block C r
  let D := occupied C
  let K : ℝ := Fintype.card (H→Y)
  let W := K^Fintype.card I
  let M : ℝ := Fintype.card I
  let a : ℝ := (Fintype.card H:ℝ)*T.card/Fintype.card Y
  have wp : 0<W := by dsimp [W,K];positivity
  have qp : 0<Fintype.card Y := Fintype.card_pos
  have kp : 0<Fintype.card (H→Y) := Fintype.card_pos
  have qreal : (0:ℝ)<Fintype.card Y := by exact_mod_cast qp
  have boundB := busy_count C r (fun _ h => trials_flip T h) (fun _ h => trials_loopless nz h)
  have b' := cross_ratio (boundB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (trials_card T) r))) (pow_pos qp _) (pow_pos qp _)
  have b : (B.card:ℝ)/K≤a^r := by simpa [K,B,C,a,Fintype.card_fun,div_pow] using b'
  have big : ((many_sites I B 1).card:ℝ)/W≤M*a^r := by
    have h := site_ratio (I:=I) B 1 kp
    simp only [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left b (by positivity))
  have occ := occupied_count C (fun _ h => trials_loopless nz h)
  have d' := cross_ratio (occ.trans (Nat.mul_le_mul_right _ (trials_card T))) qp (pow_pos qp _)
  have d : (D.card:ℝ)/K≤a := by simpa [D,K,C,a,Fintype.card_fun] using d'
  have ms : M*a≤2*(T.card:ℝ) := by
    have real : M*Fintype.card H≤2*(Fintype.card Y:ℝ) := by dsimp [M];exact_mod_cast sizes
    dsimp only [a];rw [←mul_div_assoc,div_le_iff₀ qreal]
    nlinarith only [mul_le_mul_of_nonneg_right real (Nat.cast_nonneg (α:=ℝ) T.card)]
  have p := marked_frequency (I:=I) D t kp
  have mark : ((many_sites I D t).card:ℝ)/W≤(2:ℝ)^(4*T.card)/2^t := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact p.trans ((Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left d (show 0≤M by positivity)).trans ms)).trans (exp_budget _))
  have cap := (card_le_card (block_dichotomy (I:=I) C r t v rp room)).trans (card_union_le ..)
  have real : ((heavy_blocks I C v).card:ℝ)≤(many_sites I B 1).card+((many_sites I D t).card:ℝ) := by exact_mod_cast cap
  have total := div_le_div_of_nonneg_right real wp.le
  rw [add_div] at total
  have den : heavy_fraction I T v=((heavy_blocks I C v).card:ℝ)/W := by simp [heavy_fraction,C,W,K,Fintype.card_fun]
  rw [den]
  exact total.trans (add_le_add big mark)

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.heavy_fraction
#print axioms Green51PolynomialPopularFlats.exp_budget
#print axioms Green51PolynomialPopularFlats.heavy_tail
