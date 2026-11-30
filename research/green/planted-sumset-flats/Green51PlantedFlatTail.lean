import Green51RobustOccupancyFraction
import Green51PlantedFlatCharts
import Green51PlantingScale
import Green51UniformRootTargetTail

/-! # A fixed flat is unlikely to become covered after a small number of insertions -/

open scoped Pointwise

open Finset Green53BasisHoles Green51RectangularGraphFlats Green51UniformSliceFlatLaw
namespace Green51PlantedSumsetFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem patched_probability {n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] (c : Y)
    (U : Finset (Cube n)) (u : ℕ) (K H : Submodule F (Cube n))
    (e : (K×H)≃ₗ[F] Cube n) (embed : ∀ z : H,e (0,z)=(z:Cube n)) :
    code_share (patch_codes c U u) ≤ insertion_fraction K c (target_letters H U) u := by
  have size : Fintype.card (Cube n) = Fintype.card H*Fintype.card K := by
    simpa only [Fintype.card_prod,Nat.mul_comm] using (Fintype.card_congr e.toEquiv).symm
  unfold code_share insertion_fraction
  have fun_size : Fintype.card (H→Y) = Fintype.card Y ^ Fintype.card H := Fintype.card_fun
  rw [fun_size,Nat.cast_pow,←pow_mul,←size]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast patched_chart c U u K H e embed

set_option maxHeartbeats 800000 in
theorem patched_target_bound {n m : ℕ} (large : 2^40 ≤ n) (span : n ≤ 2*m+1) (lower : m ≤ n)
    {U : Finset (Cube n)} (target : U∈Green51SidonThinning.targets (plant_dim n) univ) :
    (2:ℝ)^(n*(plant_dim n+3)+m+3)*code_share (patch_codes (0:Cube m) U (safe_insertions (plant_dim n))) ≤ 3 := by
  classical
  let k := plant_dim n
  let r := 8*(slice_cut n+1)
  let u := safe_insertions k
  let h := m/2
  let g := n*(k+3)+m+3
  obtain ⟨far,small,steps,entropy⟩ := planting_parameters n m large span lower
  change k+2<n at far
  change 2*(k+1)+1+h ≤ m at small
  change g+n ≤ h*r at steps
  change 32*(g+(u*(r+u)+r^3))+1 ≤ 2^k at entropy
  obtain ⟨H,inside,ub⟩ := target_span target
  obtain ⟨K,e,add,card⟩ := complementary_chart H
  have embed (z : H) : e (0,z)=(z:Cube n) := by simp [add]
  change Fintype.card H ≤ 2^(k+1) at ub
  obtain ⟨j,four⟩ := four_blocks H K card ub far
  let T := target_letters H U
  have size : U.card=2^k := (Green51SidonThinning.target_inside target).1
  have mini := (target_letter_count H U inside).2
  change U.card ≤ T.card+1 at mini
  have rare := coupon_loss (g:=g) (l:=u*(r+u)+r^3) (b:=T.card) (by omega)
  have cube : Fintype.card (Cube m)=2^m := by simp [Cube,Fintype.card_pi]
  have cap : Fintype.card K*Fintype.card H ≤ 2*Fintype.card (Cube m)^2 := by
    rw [card,cube,←pow_mul,Nat.mul_comm 2,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have oc := occupancy_bound (I:=↥K) (0:Cube m) T r u j four cap
  rw [cube,Nat.cast_pow,Nat.cast_ofNat] at oc
  let q : ℝ := Fintype.card K
  let s : ℝ := Fintype.card H
  have qp : 0 ≤ q := Nat.cast_nonneg _
  have sp : 0 ≤ s := Nat.cast_nonneg _
  have qs : q ≤ (2:ℝ)^n := by
    have hn := (Nat.le_mul_of_pos_right (Fintype.card K) (Fintype.card_pos (α:=↥H))).trans_eq card
    dsimp only [q]; exact_mod_cast hn
  have qsprod : q*s ≤ 2*((2:ℝ)^m)^2 := by rw [cube] at cap;dsimp only [q,s];exact_mod_cast cap
  have hs : s ≤ (2:ℝ)^(k+1) := by dsimp only [s];exact_mod_cast ub
  obtain ⟨a,b⟩ := cell_power_bounds sp qp qsprod qs hs small steps
  have bd := mul_le_mul_of_nonneg_left ((patched_probability (0:Cube m) U u K H e embed).trans oc)
    (show 0 ≤ (2:ℝ)^g by positivity)
  change (2:ℝ)^g*code_share (patch_codes (0:Cube m) U u) ≤ 3
  change _ ≤ (2:ℝ)^g*(q*(s/2^m)^r+(q*(s/2^m)^3)^r+2^(u*(r+u)+r^3)*(31/32:ℝ)^T.card) at bd
  rw [mul_add,mul_add] at bd
  linarith only [a,b,rare,bd]

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.patched_probability
#print axioms Green51PlantedSumsetFlats.patched_target_bound
