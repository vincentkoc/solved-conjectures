import Green39ForbiddenPairExtensions

/-! # A finite exponential lower bound for an independent uniform k-set -/

open Finset Real Green39SliceExtensions Green39ForbiddenPairExtensions
open scoped Classical

namespace Green39IndependentSliceProbability

variable {G : Type*} [Fintype G]

noncomputable def chance (Q : Finset G → Prop) (k : ℕ) : ℝ :=
  (good Q k).card / ((Fintype.card G).choose k : ℝ)

private theorem ratio {g h c c' b s z : ℝ} (hc : 0<c) (hd : 0<c')
    (hb : 0<b) (hs : 0<s) (step : g*(b-z)≤h*s) (count : c'*s=c*b) :
    g/c*(1-z/b) ≤ h/c' := by
  calc
    _ = g*(b-z)/(c*b) := by field_simp
    _ ≤ h*s/(c*b) := div_le_div_of_nonneg_right step (mul_pos hc hb).le
    _ = h/c' := by rw [←count]; field_simp

private theorem ratio_step (L : Finset G) (N : G → Finset G) (D j : ℕ)
    (symm : ∀ a b, b ∈ N a ↔ a ∈ N b) (deg : ∀ a, (N a).card ≤ D)
    (room : j+L.card+j*D < Fintype.card G) :
    chance (safe L N) j*(1-(L.card+j*D : ℝ)/(Fintype.card G-j)) ≤ chance (safe L N) (j+1) := by
  let p := Fintype.card G
  have hj : j<p := by dsimp [p]; omega
  have q : L.card ≤ p-j := by dsimp [p]; omega
  have q' : j*D ≤ p-j-L.card := by dsimp [p]; omega
  have h := (Nat.cast_le (α:=ℝ)).mpr (count_avoiding L N D j symm deg)
  have hcount : ((p.choose (j+1) : ℕ) : ℝ)*(j+1) = (p.choose j : ℝ)*(p-j) := by
    have e := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq p j)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj.le] using e
  change (↑((good (safe L N) j).card*(p-j-L.card-j*D)) : ℝ) ≤ _ at h
  push_cast [Nat.cast_sub q',Nat.cast_sub q,Nat.cast_sub hj.le] at h
  apply ratio (by exact_mod_cast Nat.choose_pos hj.le) (by exact_mod_cast Nat.choose_pos hj)
    (sub_pos.mpr (by exact_mod_cast hj : (j:ℝ) < (p:ℝ))) (by positivity) _ hcount
  linarith only [h]

private theorem survival {b z u : ℝ} (hz : 0≤z) (hu : 0<u) (gap : u ≤ b-z) :
    exp (-z/u) ≤ 1-z/b := by
  have hb : 0<b := by linarith
  have bz : 0<b-z := hu.trans_le gap
  have pos : 0<1-z/b := sub_pos.mpr ((div_lt_one hb).mpr (by linarith))
  rw [←exp_log pos,exp_le_exp]
  have h := one_sub_inv_le_log_of_pos pos
  calc
    -z/u ≤ -z/(b-z) := by
      rw [neg_div,neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_left hz hu gap)
    _ = 1-(1-z/b)⁻¹ := by field_simp [(ne_of_gt bz),(ne_of_gt pos)]; ring
    _ ≤ _ := h

/-- The loss exponent has a loop term kL and a pair term D k(k-1)/2. -/
theorem probability_lower (L : Finset G) (N : G → Finset G) (D k : ℕ)
    (symm : ∀ a b, b ∈ N a ↔ a ∈ N b) (deg : ∀ a, (N a).card ≤ D)
    (room : k+L.card+k*D < Fintype.card G) :
    exp (-(k*L.card + (k:ℝ)*(k-1)/2*D) /
      (Fintype.card G - k - L.card - k*D : ℝ)) ≤ chance (safe L N) k := by
  let u : ℝ := Fintype.card G-k-L.card-k*D
  have hr : (k:ℝ)+L.card+k*D < Fintype.card G := by exact_mod_cast room
  have hp : 0<u := by dsimp [u]; linarith
  let loss := fun j : ℕ => (j:ℝ)*L.card+(j:ℝ)*(j-1)/2*D
  have induct (j : ℕ) (hj : j ≤ k) : exp (-(loss j)/u) ≤ chance (safe L N) j := by
    induction j with
    | zero =>
      have single : good (safe L N) 0 = {∅} := by
        ext S
        simp [safe,Finset.card_eq_zero]
        rintro rfl
        simp
      simp [loss,chance,single]
    | succ j ih =>
      have jk : j ≤ k := by omega
      have step := ratio_step L N D j symm deg (by nlinarith [Nat.mul_le_mul_right D jk])
      have z : 0≤(L.card:ℝ)+j*D := by positivity
      have gap : u ≤ ((Fintype.card G:ℝ)-j)-(L.card+j*D : ℝ) := by
        have cmp : (j:ℝ)*D ≤ k*D := by exact_mod_cast Nat.mul_le_mul_right D jk
        have jq : (j:ℝ)≤k := by exact_mod_cast jk
        dsimp [u]
        linarith
      have safeprob : 0 ≤ chance (safe L N) j := by unfold chance; positivity
      calc
        exp (-(loss (j+1))/u) = exp (-(loss j)/u)*exp (-(L.card+j*D : ℝ)/u) := by
          rw [←exp_add]
          congr 1
          simp only [loss,Nat.cast_add,Nat.cast_one]
          ring
        _ ≤ chance (safe L N) j*(1-(L.card+j*D : ℝ)/(Fintype.card G-j)) :=
          mul_le_mul (ih jk) (survival z hp gap) (exp_pos _).le safeprob
        _ ≤ _ := step
  exact induct k le_rfl

#print axioms probability_lower

end Green39IndependentSliceProbability
