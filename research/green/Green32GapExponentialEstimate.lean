import Green32ArcEntranceCounting

/-! # Exponential costs for finding an empty window on the uniform slice -/

namespace Green32GapExponentialEstimate

open Finset Real Green32DilateMaxGapCertificate
open scoped Classical Pointwise

theorem bound (I : Finset (ZMod p)) [Fact p.Prime] (nz : ∀ d∈I,d≠0) (present : I.Nonempty)
    {L k D s : ℕ} (lp : 0<L) (room : 2*L+k<p) (small : 2*s^2<p) (cut : D<p) :
    let H : ℕ := (L/(s+1)+1)^2*(s/(D+1)+1)
    let u : ℝ := (L:ℝ)*k/((p-L-k:ℕ):ℝ)
    let a : ℝ := ((2*D+1)^2+1:ℕ)/(I.card*((p/L:ℕ):ℝ))
    1 ≤ chance I L k*(a*exp u + exp ((H:ℝ)*k/p + 2*(u-(L:ℝ)*k/p))) := by
  intro H u a
  let q : ℝ := ((p-L).choose k:ℝ)/p.choose k
  let z : ℝ := ((p-(2*L-H)).choose k:ℝ)/p.choose k
  have qlow : exp (-u) ≤ q := (Green39SpacingAvoidanceSandwich.sandwich (by omega : L+k<p)).1
  have qp : 0<q := (exp_pos _).trans_le qlow
  have zp : 0≤z := by dsimp [z]; positivity
  have qi : q⁻¹ ≤ exp u := by
    rw [inv_eq_one_div,div_le_iff₀ qp]
    calc 1 = exp u * exp (-u) := by rw [←exp_add];simp
         _ ≤ _ := mul_le_mul_of_nonneg_left qlow (exp_pos _).le
  have zh : z ≤ exp (-((2*L-H:ℕ):ℝ)*k/p) := by
    simpa [neg_mul,neg_div] using
      (Green39SpacingAvoidanceSandwich.sandwich (by omega : 2*L-H+k<p)).2
  have cost : z/q^2 ≤ exp ((H:ℝ)*k/p+2*(u-(L:ℝ)*k/p)) := by
    have ratio := mul_le_mul zh (pow_le_pow_left₀ (inv_nonneg.mpr qp.le) qi 2)
      (sq_nonneg _) (exp_pos _).le
    rw [inv_pow,←div_eq_mul_inv,←exp_nat_mul,←exp_add] at ratio
    apply ratio.trans (exp_le_exp.mpr ?_)
    have diff : 2*(L:ℝ)-(H:ℝ) ≤ ((2*L-H:ℕ):ℝ) := by
      have hh : 2*(L:ℝ) ≤ ((2*L-H:ℕ):ℝ)+(H:ℝ) := by exact_mod_cast (by omega : 2*L ≤ 2*L-H+H)
      linarith only [hh]
    have w := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right diff (Nat.cast_nonneg k)) (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    push_cast; linear_combination w
  have aa : 0≤a := by dsimp [a];positivity
  have sum := add_le_add (mul_le_mul_of_nonneg_left qi aa) cost
  have h := lower I nz present lp (by omega : L+k≤p) small cut
  change 1 ≤ chance I L k*(_/(_*q)+z/q^2) at h
  rw [div_mul_eq_div_div,div_eq_mul_inv _ q] at h
  apply h.trans (mul_le_mul_of_nonneg_left sum ?_)
  unfold chance; positivity

end Green32GapExponentialEstimate

#print axioms Green32GapExponentialEstimate.bound
