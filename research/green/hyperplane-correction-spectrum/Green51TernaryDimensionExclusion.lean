import Green51TernaryDimensionPhases
import Green51DyadicCircuitBudget

/-! # Excluding small dyadic coset counts from near-optimal circuit loads -/

open scoped Pointwise

open Finset
namespace Green51CircuitQuantization

set_option maxHeartbeats 550000 in
theorem no_phase {d h t : ℕ} (hd : 16≤d) (dims : t+h=3*2^d)
    (rank : denominator d≤h+1)
    (scarce : ∀ δ : ℝ, 0≤δ → (∀ b : ℕ, δ≤|((h+1:ℕ):ℝ)*b-(2:ℝ)^t|) →
      (denominator d:ℝ)*δ≤5*(2:ℝ)^t*((h+1:ℕ)-denominator d:ℝ)) : False := by
  let u : ℝ := (2:ℝ)^d
  let Q : ℝ := (2:ℝ)^t
  let g : ℝ := (h+1:ℕ)
  let B : ℝ := denominator d
  obtain ⟨cap,big,defn,space⟩ := denominator_bounds hd
  have tcap : t≤ spanLoss d := by omega
  have power : 2^t≤2^(spanLoss d) := Nat.pow_le_pow_right (by decide) tcap
  have reserveN := (Nat.mul_le_mul_left (64*(d+1)) power).trans space
  have reserve : 64*((d:ℝ)+1)*Q≤u^2 := by dsimp only [u,Q,g,B]; exact_mod_cast reserveN
  have larg : 64*((d:ℝ)+1)≤u := by dsimp only [u,Q,g,B]; exact_mod_cast exponential_reserve hd
  have hB : 2*u≤B := by dsimp only [u,Q,g,B]; exact_mod_cast big
  have hgu : 2*u≤g := by dsimp only [u,Q,g,B]; exact_mod_cast big.trans rank
  have dt : g-B≤2*(d:ℝ) := by
    have v : h+1≤denominator d+2*d := by omega
    have w : g≤B+2*(d:ℝ) := by dsimp only [u,Q,g,B]; exact_mod_cast v
    linarith only [w]
  have u0 : 0<u := by dsimp [u];positivity
  have q0 : 0<Q := by dsimp [Q];positivity
  change ∀ δ : ℝ, 0≤δ → (∀ b : ℕ, δ≤|g*b-Q|) → B*δ≤5*Q*(g-B) at scarce
  have cost := mul_le_mul_of_nonneg_left dt (show 0≤5*Q by positivity)
  by_cases split : t<d
  · have hq : Q≤u := by dsimp only [u,Q,g,B]; exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) split.le
    have z := scarce Q q0.le (small_phase q0.le (by linarith only [hq,hgu]))
    have x : B≤5*(g-B) := by
      apply le_of_mul_le_mul_right (a:=Q) _ q0
      linarith only [z]
    linarith only [x,dt,larg,hB,(show 0≤(d:ℝ) by positivity)]
  · have ht : d≤t := by omega
    have bound : |3*u-g|≤2*(d:ℝ)+1 := by
      have eq : (t:ℝ)+g=3*u+1 := by dsimp only [u,Q,g,B]; exact_mod_cast (show t+(h+1)=3*2^d+1 by omega)
      have few : (t:ℝ)≤2*d := by exact_mod_cast tcap.trans cap
      exact abs_le.mpr ⟨by linarith only [eq,(show 0≤(t:ℝ) by positivity),(show 0≤(d:ℝ) by positivity)],by linarith only [eq,few]⟩
    have slow := mul_le_mul_of_nonneg_right bound q0.le
    have step : |3*u-g| * Q≤u^2/2 := by nlinarith only [slow,reserve,mul_nonneg ((show 0≤(d:ℝ) by positivity)) q0.le,q0]
    have z := scarce (u/2) (by positivity) (fun m => shifted_phase u0 q0.le hgu step _ (power_phase d t m ht))
    have floor := mul_le_mul_of_nonneg_right hB u0.le
    nlinarith only [z,floor,reserve,cost,q0,mul_nonneg ((show 0≤(d:ℝ) by positivity)) q0.le]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.no_phase
