import Green39RemoteDifferenceBound

/-! # Uniform decay of the contribution from distant shifts on a critical slice -/

open Real Green39RemoteDifferenceBound

namespace Green39HalfSampleRemainder

theorem half_bound {n k D : ℕ} (big : 4≤k) (kn : k≤n) (top : n≤2*k^2) :
    remainder n k (k/2) (D*k) ≤ 18*k*exp (-(D:ℝ)/6) := by
  let j := k/2
  have jr : (k:ℝ) ≤ 3*(j:ℝ) := by
    exact_mod_cast (show k≤3*j by dsimp [j];omega)
  have sr : (k:ℝ) ≤ 3*((k-j:ℕ):ℝ) := by
    exact_mod_cast (show k≤3*(k-j) by dsimp [j];omega)
  have jh : (k:ℝ) ≤ 2*((j:ℝ)+1) := by
    exact_mod_cast (show k≤2*(j+1) by dsimp [j];omega)
  have sh : (k:ℝ) ≤ 2*(((k-j:ℕ):ℝ)+1) := by
    exact_mod_cast (show k≤2*(k-j+1) by dsimp [j];omega)
  have kr : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have bound : (n:ℝ)≤2*(k:ℝ)^2 := by exact_mod_cast top
  have nj : 0<n-j := by dsimp [j];omega
  have np : 0<n := by omega
  have exp_le (v w : ℕ) (wp : 0<w) (wn : w≤n) (large : (k:ℝ)≤3*(v:ℝ)) :
      exp (-((D*k:ℕ):ℝ)*v/w) ≤ exp (-(D:ℝ)/6) := by
    apply exp_le_exp.mpr
    have ww : 0<(w:ℝ) := by exact_mod_cast wp
    have vs : (w:ℝ)≤6*(k:ℝ)*v := by
      have g : (w:ℝ)≤n := by exact_mod_cast wn
      nlinarith only [g,bound,mul_le_mul_of_nonneg_left large (Nat.cast_nonneg k)]
    have cross := mul_le_mul_of_nonneg_left vs (Nat.cast_nonneg D)
    apply (div_le_iff₀ ww).mpr
    push_cast;nlinarith only [cross]
  have fac (v w : ℕ) (wn : w≤n) (large : (k:ℝ)≤2*((v:ℝ)+1)) :
      1+2*(w:ℝ)/((v:ℝ)+1) ≤ 9*k := by
    have ww : (w:ℝ)≤n := by exact_mod_cast wn
    have den : 0<(v:ℝ)+1 := by positivity
    have hi : 2*(w:ℝ)/((v:ℝ)+1) ≤ 8*k :=
      (div_le_iff₀ den).mpr (by nlinarith only [ww,bound,
        mul_le_mul_of_nonneg_left large (Nat.cast_nonneg k)])
    linarith only [hi,kr]
  have a := exp_le (k-j) (n-j) nj (by omega) sr
  have b := exp_le j n np le_rfl jr
  have u := fac j (n-j) (by omega) jh
  have v := fac (k-j) (n-k) (by omega) sh
  unfold remainder
  change exp (-((D*k:ℕ):ℝ)*(k-j:ℕ)/(n-j:ℕ))*(1+2*((n-j:ℕ):ℝ)/((j:ℝ)+1))+
    exp (-((D*k:ℕ):ℝ)*j/n)*(1+2*((n-k:ℕ):ℝ)/((k-j:ℕ)+1)) ≤ _
  have j1 := mul_le_mul a u (by positivity) (exp_pos _).le
  have j2 := mul_le_mul b v (by positivity) (exp_pos _).le
  nlinarith only [j1,j2]

#print axioms half_bound

end Green39HalfSampleRemainder
