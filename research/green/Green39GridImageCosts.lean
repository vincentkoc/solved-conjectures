import Green39ThreeSetScales
import Green39SelectionPowerCosts

/-! # Hitting every large grid image with one final cube-root list -/

open Real Green39ThreeSetScales

namespace Green39GridImageCosts

noncomputable def imagesNeeded (t : ℝ) : ℕ := ⌊t^64/100000⌋₊
noncomputable def lastLength (t z : ℝ) : ℕ := ⌈1000000*t^32*z^2⌉₊

theorem costs {k N : ℕ} {z t : ℝ} (large : 1000000 ≤ t) (zz : 1 ≤ z)
    (power : t^96=k) (np : 0 < N) (logs : log (N:ℝ) ≤ 4*z) :
    imagesNeeded t*(192*192) < probes t*probes t ∧
    (∀ m : ℕ,k ≤ m → (m:ℝ) ≤ k*z → N*(m-imagesNeeded t)^(lastLength t z) < m^(lastLength t z)) ∧
    (lastLength t z:ℝ) ≤ 2000000*t^32*z^2 := by
  have one : 1 ≤ t := by linarith
  have tp := zero_lt_one.trans_le one
  have kp : (0:ℝ) < k := power ▸ pow_pos tp _
  have zp := zero_lt_one.trans_le zz
  have xl := Nat.floor_le (show 0 ≤ t^64/100000 by positivity)
  have xu := Nat.lt_floor_add_one (t^64/100000)
  have vl := Nat.le_ceil (1000000*t^32*z^2)
  have vu := Nat.ceil_lt_add_one (show 0 ≤ 1000000*t^32*z^2 by positivity)
  change (imagesNeeded t:ℝ) ≤ _ at xl
  change _ < (imagesNeeded t:ℝ)+1 at xu
  change _ ≤ (lastLength t z:ℝ) at vl
  change (lastLength t z:ℝ) < _ at vu
  have big : (200000:ℝ) ≤ t^64 := (show (200000:ℝ) ≤ t by linarith).trans
    (by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 64))
  have xl' : t^64/200000 ≤ imagesNeeded t := by linarith only [xu,big]
  have sl := (rounded one 32).1
  change t^32 ≤ (probes t:ℝ) at sl
  have small : (imagesNeeded t:ℝ) ≤ k := by
    rw [←power]
    apply xl.trans
    exact (by linarith only [pow_nonneg tp.le 64] : t^64/100000 ≤ t^64).trans (pow_le_pow_right₀ one (by decide))
  refine ⟨?_,?_,?_⟩
  · have save : (imagesNeeded t:ℝ)*(192*192) < t^64 := by linarith only [xl,big]
    rw [show t^64=t^32*t^32 by ring] at save
    exact_mod_cast save.trans_le (mul_le_mul sl sl (by positivity) (by positivity))
  · intro m km cap
    apply Green39SelectionPowerCosts.second (by exact_mod_cast kp.trans_le (by exact_mod_cast km : (k:ℝ) ≤ m)) np
      ((by exact_mod_cast small : imagesNeeded t ≤ k).trans km)
    have budget := mul_le_mul logs cap (show 0 ≤ (m:ℝ) by positivity) (by positivity)
    have hit := mul_le_mul xl' vl (by positivity) (show 0 ≤ (imagesNeeded t:ℝ) by positivity)
    have id : t^64/200000*(1000000*t^32*z^2)=5*(k:ℝ)*z^2 := by rw [←power];ring
    rw [id] at hit
    nlinarith only [budget,hit,mul_pos kp (sq_pos_of_pos zp)]
  · have e := mul_le_mul (one_le_pow₀ one (n:=32)) (one_le_pow₀ zz (n:=2)) (by norm_num : (0:ℝ) ≤ 1) (by positivity)
    linarith only [vu,e]

#print axioms costs

end Green39GridImageCosts
