import Green39ContainerTailRates
import Green39ManyTestScales

/-! # Uniform intersection control for logarithmic-growth test sets at critical density -/

open Real Filter Topology Green39ContainerTailRates
open Green39UniformTestFibres Green39IndependentSliceProbability

namespace Green39ManyTestFibreCosts

open Green39ManyTestScales

theorem scales {k N n D : ℕ} {z t : ℝ} (dd : 4≤D) (zz : 1≤z)
    (tt : 100*((D+2:ℕ):ℝ)+100≤t) (lin : z≤t)
    (poly : (3*z)^((D+2)+(D+2))*z≤t) (power : t^D=k) (size : (n:ℝ)≤k*z)
    (square : k*k≤N) (logs : log (N:ℝ)≤4*z) :
    (⌈z⌉₊+1)^(D+2)*n < (branches t)^(D+2) ∧
    half t+half t≤k ∧ 0<branches t ∧ 0<half t ∧
    2*((((⌈z⌉₊+1)^((D+2)+(D+2))*n:ℕ):ℝ)*((k:ℝ)/N))^2 ≤ half t ∧
    (2*(((D+2)*branches t+1:ℕ):ℝ)+1)*log N+z ≤ (half t:ℝ)/2 := by
  have one : 1≤t := by push_cast at tt;linarith
  have tp : 0<t := zero_lt_one.trans_le one
  have zp := zero_lt_one.trans_le zz
  have kp : (0:ℝ)<k := power ▸ pow_pos tp _
  have np : (0:ℝ)<N := (mul_pos kp kp).trans_le (by exact_mod_cast square)
  have cz : ((⌈z⌉₊+1:ℕ):ℝ) ≤ 3*z := by
    have := Nat.ceil_lt_add_one zp.le
    push_cast
    linarith
  have b : t ≤ (branches t:ℝ) ∧ (branches t:ℝ) ≤ 2*t := by simpa [branches] using Green39ThreeSetScales.rounded one 1
  have m := Green39ThreeSetScales.rounded one 3
  change t^3 ≤ (half t:ℝ) ∧ (half t:ℝ) ≤ 2*t^3 at m
  have volume : ((((⌈z⌉₊+1)^((D+2)+(D+2))*n:ℕ):ℝ)) ≤ k*t := by
    push_cast
    calc
      _ ≤ (3*z)^((D+2)+(D+2))*(k*z) := mul_le_mul (pow_le_pow_left₀ (by positivity) (by simpa using cz) _) size (by positivity) (by positivity)
      _ = k*((3*z)^((D+2)+(D+2))*z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left poly kp.le
  have small : (⌈z⌉₊+1)^(D+2)*n ≤ (⌈z⌉₊+1)^((D+2)+(D+2))*n :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega : D+2≤(D+2)+(D+2)))
  have stop : ((⌈z⌉₊+1)^(D+2)*n:ℕ)<((branches t)^(D+2):ℝ) := calc
    _ ≤ (k:ℝ)*t := (show (((⌈z⌉₊+1)^(D+2)*n:ℕ):ℝ)≤_ from by exact_mod_cast small).trans volume
    _ = t^(D+1) := by rw [←power,pow_succ]
    _ < t^(D+2) := pow_lt_pow_right₀ (by push_cast at tt;linarith) (by omega)
    _ ≤ _ := pow_le_pow_left₀ tp.le b.1 _
  have fit : (half t:ℝ)+half t≤k := by
    rw [←power]
    exact (show (half t:ℝ)+half t≤4*t^3 by linarith only [m.2]).trans
      (Green39ThreeSetScales.absorb one (by push_cast at tt;linarith : (4:ℝ)≤t) (by omega : 3<D))
  have rate : (k:ℝ)/N ≤ 1/k := (div_le_div_iff₀ np kp).mpr (by simpa using (show (k:ℝ)*k≤N by exact_mod_cast square))
  have cap : ((((⌈z⌉₊+1)^((D+2)+(D+2))*n:ℕ):ℝ))*((k:ℝ)/N)≤t := by
    calc
      _ ≤ ((k:ℝ)*t)*(1/k) := mul_le_mul volume rate (by positivity) (by positivity)
      _ = _ := by field_simp
  have bd : 2*((((⌈z⌉₊+1)^((D+2)+(D+2))*n:ℕ):ℝ)*((k:ℝ)/N))^2 ≤ half t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cap 2) (by norm_num : (0:ℝ)≤2)).trans
      ((Green39ThreeSetScales.absorb one (by push_cast at tt;linarith : (2:ℝ)≤t) (by decide : 2<3)).trans m.1)
  have cost : (2*(((D+2)*branches t+1:ℕ):ℝ)+1)*log N+z ≤ (half t:ℝ)/2 := by
    let l : ℝ := (D+2:ℕ)
    have lp : 0≤l := by dsimp [l];positivity
    have a : 2*(((D+2)*branches t+1:ℕ):ℝ)+1 ≤ (4*l+3)*t := by
      push_cast
      change 2*((D+2:ℝ)*(branches t:ℝ)+1)+1 ≤ _
      have bb := mul_le_mul_of_nonneg_left b.2 lp
      dsimp [l] at bb ⊢
      push_cast at bb ⊢
      linarith only [bb,one]
    have h := mul_le_mul a (logs.trans (by linarith : 4*z≤4*t)) (log_nonneg (by exact_mod_cast (show 1≤N by exact_mod_cast (show 0<N by exact_mod_cast np)))) (by positivity)
    have zbound : z ≤ t^2 := lin.trans (by simpa using pow_le_pow_right₀ one (by decide : 1≤2))
    have save := Green39ThreeSetScales.absorb one (show 32*l+26≤t by dsimp [l];push_cast at tt ⊢;linarith) (by decide : 2<3)
    rw [show (4*l+3)*t*(4*t)=(16*l+12)*t^2 by ring] at h
    linarith only [h,zbound,save,m.1]
  exact ⟨by exact_mod_cast stop,by exact_mod_cast fit,by exact_mod_cast tp.trans_le b.1,
    by exact_mod_cast (pow_pos tp 3).trans_le m.1,bd,cost⟩

#print axioms scales

end Green39ManyTestFibreCosts
