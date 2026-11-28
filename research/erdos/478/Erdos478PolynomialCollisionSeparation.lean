import Erdos478PrimeSpacingDensity

/-! # Polynomial bounds for the gap lengths and the distance between starts -/
namespace Erdos478.PrimeSpacing
open Real Finset Filter Topology
open scoped Classical
noncomputable section

def powerCut (A : ℕ) (a : ℝ) (p : ℕ) := A*⌊(p:ℝ)^a⌋₊

theorem powerCut_mono (A : ℕ) {a : ℝ} (ha : 0≤a) : Monotone (powerCut A a) := by
  intro x y h
  exact Nat.mul_le_mul_left _ (Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr h) ha))

private theorem cut_bound (A : ℕ) (a : ℝ) (X : ℕ) :
    (powerCut A a X : ℝ)≤A*(X:ℝ)^a := by
  unfold powerCut
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)

theorem budget_power_bound {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 4*a+b<1)
    (A B : ℕ) {N : ℕ} (large : A+B+2≤N) :
    budget (powerCut A a N) (powerCut B b N) ≤
      (2*((B:ℝ)+1)*(A:ℝ)^4)*(N:ℝ)^(4*a+b)*log N := by
  let X : ℝ := N
  let K : ℝ := powerCut A a N
  let S : ℝ := powerCut B b N
  have num : (A:ℝ)+B+2≤X := by dsimp [X];exact_mod_cast large
  have x : 1≤X := by dsimp [X];exact_mod_cast (by omega : 1≤N)
  have xx : 0<X := by linarith
  have k : K≤A*X^a := cut_bound A a N
  have s : S≤B*X^b := cut_bound B b N
  have one : 1≤X^b := Real.one_le_rpow x hb
  have ax : X^a≤X := by simpa using Real.rpow_le_rpow_of_exponent_le x (by linarith : a≤1)
  have bx : X^b≤X := by simpa using Real.rpow_le_rpow_of_exponent_le x (by linarith : b≤1)
  have sz : S+K+2≤X^2 := by
    have k' := k.trans (mul_le_mul_of_nonneg_left ax (Nat.cast_nonneg _))
    have s' := s.trans (mul_le_mul_of_nonneg_left bx (Nat.cast_nonneg _))
    nlinarith only [k',s',x,mul_le_mul_of_nonneg_right num xx.le]
  have l : log (S+K+2)≤2*log X := by
    have z : 0<S+K+2 := by dsimp [S,K];positivity
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log z sz
  have w : (S+1)*K^4≤((B:ℝ)+1)*A^4*X^(4*a+b) := by
    have left : S+1≤((B:ℝ)+1)*X^b := by nlinarith only [s,one]
    have right := pow_le_pow_left₀ (by dsimp [K];positivity : 0≤K) k 4
    have combined := mul_le_mul left right (by positivity) (by positivity)
    rw [mul_pow] at combined
    rw [show 4*a+b=b+a*(4:ℕ) by ring,Real.rpow_add xx,Real.rpow_mul_natCast xx.le]
    convert! combined using 1;ring
  have z : 0≤log (S+K+2) := by
    apply log_nonneg
    linarith [show 0≤S from Nat.cast_nonneg _,show 0≤K from Nat.cast_nonneg _]
  have wl := mul_le_mul w l z (by positivity)
  change (S+1)*K^4*log (S+K+2)≤_
  calc
    _≤((B:ℝ)+1)*A^4*X^(4*a+b)*(2*log X) := wl
    _=_ := by dsimp [X];ring

private theorem power_budget {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 4*a+b<1)
    (A B : ℕ) {N : ℕ} (large : A+B+2≤N) :
    budget (powerCut A a N) (powerCut B b N)/N ≤
      (2*((B:ℝ)+1)*(A:ℝ)^4)*(log N/(N:ℝ)^(1-(4*a+b))) := by
  let X : ℝ := N
  let C := 2*((B:ℝ)+1)*(A:ℝ)^4
  have xx : 0<X := by dsimp [X];exact_mod_cast (by omega : 0<N)
  have wl := budget_power_bound ha hb h A B large
  change budget _ _≤C*X^(4*a+b)*log X at wl
  have split : X^(4*a+b)*X^(1-(4*a+b))=X := by
    rw [← Real.rpow_add xx,show 4*a+b+(1-(4*a+b))=1 by ring,Real.rpow_one]
  change budget _ _/X ≤ C*(log X/X^(1-(4*a+b)))
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ xx (Real.rpow_pos_of_pos xx _)).mpr
  calc
    _≤(C*X^(4*a+b)*log X)*X^(1-(4*a+b)) := mul_le_mul_of_nonneg_right wl (Real.rpow_nonneg xx.le _)
    _=(C*log X)*(X^(4*a+b)*X^(1-(4*a+b))) := by ring
    _=_ := by rw [split]

/-- For a density-one set of primes, simultaneously over all starting positions,
distinct collisions of lengths at most A floor(p^a) have their starting points
more than B floor(p^b) apart whenever 4a+b<1. -/
theorem polynomial_separation {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : 4*a+b<1) (A B : ℕ) :
    Tendsto (fun X => exceptionalFraction X (powerCut A a) (powerCut B b)) atTop (𝓝 0) := by
  apply exceptional_density_zero (powerCut_mono A ha) (powerCut_mono B hb)
  have decay := (isLittleO_log_rpow_atTop (by linarith : 0<1-(4*a+b))).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have upper : Tendsto (fun X : ℕ => (2*((B:ℝ)+1)*(A:ℝ)^4)*(log X/(X:ℝ)^(1-(4*a+b)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using decay.const_mul (2*((B:ℝ)+1)*(A:ℝ)^4)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · apply Eventually.of_forall
    intro X
    unfold budget
    have l : 1≤(powerCut B b X:ℝ)+powerCut A a X+2 := by linarith [Nat.cast_nonneg (α:=ℝ) (powerCut B b X),Nat.cast_nonneg (α:=ℝ) (powerCut A a X)]
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg l)) (Nat.cast_nonneg _)
  · exact (eventually_ge_atTop (A+B+2)).mono fun _ hx => power_budget ha hb h A B hx

#print axioms powerCut
#print axioms powerCut_mono
#print axioms budget_power_bound
#print axioms polynomial_separation
end
end Erdos478.PrimeSpacing
