import Green40PlateauDensity

/-! # Asymptotic densities at the ends of binary redundancy intervals -/

open Filter Topology Green40 Green40RadiusTwoBall Green40PlateauDensity Green40CodeBasisThreshold
  Green33AllOddBinaryBases
open scoped ENNReal

namespace Green40ThresholdPeaks

private lemma inv_limit : Tendsto (fun m : ℕ => (1:ℝ)/2^(m+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1))

private theorem peak_limit (N d : ℕ → ℕ) {c t : ℝ}
    (hc : Tendsto (fun m => (N m:ℝ)/2^(m+1)) atTop (𝓝 c))
    (hd : ∀ m, t*(2*(2:ℝ)^(d m)) = (2^(m+1):ℝ)*2^(m+1)) :
    Tendsto (fun m => ratio (N m) (d m)) atTop (𝓝 (ENNReal.ofReal (t*c^2))) := by
  have h := (((hc.mul hc).add (hc.mul inv_limit)).add ((inv_limit.mul inv_limit).const_mul 2)).const_mul t
  simp only [mul_zero,add_zero] at h
  rw [←sq c] at h
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr
  intro m
  have v : 2*(Nat.card (hammingBall (N m) 2):ℝ)=(N m:ℝ)^2+N m+2 := by exact_mod_cast volume (N m)
  let D := (2:ℝ)^(m+1)
  have hD : D≠0 := by dsimp [D]; positivity
  have k : t*(2*(2:ℝ)^d m)=D*D := hd m
  have val : t*((N m/D)*(N m/D)+(N m/D)*(1/D)+2*((1/D)*(1/D))) =
      (Nat.card (hammingBall (N m) 2):ℝ)/2^d m := by
    rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,mul_div_assoc',←add_div,
      ←k,mul_div_assoc']
    have ht : t≠0 := by intro hz; rw [hz,zero_mul] at k; exact (mul_ne_zero hD hD) k.symm
    field_simp
    nlinarith [v]
  change ENNReal.ofReal (t*((N m/D)*(N m/D)+(N m/D)*(1/D)+2*((1/D)*(1/D))))=_
  rw [val,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num),ratio]
  norm_num

theorem odd_peak :
    Tendsto (fun m => ratio (basisSize (2*m+1)) (2*m)) atTop (𝓝 2) := by
  have h := peak_limit (fun m => basisSize (2*m+1)) (fun m => 2*m) (t:=2) odd_minimum_limit
    (fun m => by rw [←pow_succ',←pow_succ',←pow_add]; congr 1; omega)
  simpa using h

theorem even_peak {c : ℝ} (hc : Tendsto (fun m => (basisSize (2*m):ℝ)/2^m) atTop (𝓝 c)) :
    Tendsto (fun m => ratio (basisSize (2*(m+1))) (2*m+1)) atTop (𝓝 (ENNReal.ofReal (c^2))) := by
  have h := peak_limit _ (fun m => 2*m+1) (t:=1) (hc.comp (tendsto_add_atTop_nat 1))
    (fun m => by rw [one_mul,←pow_succ',←pow_add]; congr 1; omega)
  simpa [Function.comp_def] using h

theorem even_predecessor_peak {c : ℝ} (hc : Tendsto (fun m => (basisSize (2*m):ℝ)/2^m) atTop (𝓝 c)) :
    Tendsto (fun m => ratio (basisSize (2*(m+1))-2) (2*m+1)) atTop (𝓝 (ENNReal.ofReal (c^2))) := by
  have hn := hc.comp (tendsto_add_atTop_nat 1)
  have low := hn.sub (inv_limit.const_mul 2)
  simp only [mul_zero,sub_zero] at low
  have seq : Tendsto (fun m => ((basisSize (2*(m+1))-2:ℕ):ℝ)/2^(m+1)) atTop (𝓝 c) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le low hn
    · intro m
      change (basisSize (2*(m+1)):ℝ)/_ - 2*(1/_) ≤ _
      rw [mul_div_assoc',mul_one,←sub_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : basisSize (2*(m+1)) ≤ basisSize (2*(m+1))-2+2 := by omega
      have hr : (basisSize (2*(m+1)):ℝ)≤(basisSize (2*(m+1))-2:ℕ)+2 := by exact_mod_cast h
      linarith
    · intro m
      apply div_le_div_of_nonneg_right _ (by positivity)
      change ((basisSize (2*(m+1))-2:ℕ):ℝ) ≤ (basisSize (2*(m+1)):ℝ)
      exact_mod_cast Nat.sub_le (basisSize (2*(m+1))) 2
  have h := peak_limit _ (fun m => 2*m+1) (t:=1) seq
    (fun m => by rw [one_mul,←pow_succ',←pow_add]; congr 1; omega)
  simpa using h

#print axioms odd_peak
#print axioms even_peak
#print axioms even_predecessor_peak
end Green40ThresholdPeaks
