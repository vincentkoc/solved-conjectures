import FeitThompsonPrimePole

/-! # Truncating the prime Dirichlet mass at an ordinary integer cutoff -/

open Finset Real CunninghamChain.PrimeMass
namespace FeitThompsonPrimeConjecture.PrimeRows

noncomputable def partialLog (A : Set ℕ) (z : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ range (z+1), weight A n/(n:ℝ)^(1+t)

theorem truncated_mass (A : Set ℕ) {z : ℕ} (hz : 1<z) {t : ℝ} (ht : 0<t) :
    mass A (1+t) ≤ partialLog A z t + (2/(t*log z))*mass A (1+t/2) := by
  classical
  let S := range (z+1)
  let f (n : ℕ) := weight A n/(n:ℝ)^(1+t)
  let g (n : ℕ) := weight A n/(n:ℝ)^(1+t/2)
  let L := 2/(t*log z)
  have zpos : (0:ℝ)<z := by exact_mod_cast (by omega : 0<z)
  have lg : 0<log (z:ℝ) := log_pos (by exact_mod_cast hz)
  have lnn : 0≤L := by dsimp [L]; positivity
  have gn (n : ℕ) : 0 ≤ g n := div_nonneg (weight_nonneg A n) (by positivity)
  have bound (n : ℕ) (hn : n∉S) : f n ≤ L*g n := by
    have bigger : z<n := by simpa [S] using hn
    have npos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have logs : log (z:ℝ) ≤ log (n:ℝ) := log_le_log zpos (by exact_mod_cast bigger.le)
    have ex := (le_div_iff₀ (show 0<t/2 by linarith)).mp
      (log_le_rpow_div npos.le (show 0<t/2 by linarith))
    have factor : 1/((n:ℝ)^(t/2)) ≤ L := by
      dsimp only [L]
      rw [div_le_div_iff₀ (rpow_pos_of_pos npos _) (mul_pos ht lg)]
      nlinarith only [ex,mul_le_mul_of_nonneg_right logs (show 0≤t/2 by linarith)]
    have eq : f n = (1/((n:ℝ)^(t/2)))*g n := by
      dsimp [f,g]
      rw [show 1+t=(1+t/2)+(t/2) by ring,rpow_add npos]
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right factor (gn n)
  let short := fun n => if n∈S then f n else 0
  have sh : Summable short := summable_of_ne_finset_zero (s:=S) fun n hn => by simp [short,hn]
  have each (n : ℕ) : f n ≤ short n+L*g n := by
    by_cases hn : n∈S
    · simpa [short,hn] using (mul_nonneg lnn (gn n))
    · simpa [short,hn] using bound n hn
  have gs : Summable g := summable_weight A (by linarith : 1<1+t/2)
  have major := (summable_weight A (by linarith : 1<1+t)).tsum_le_tsum each
    (sh.add (gs.mul_left L))
  rw [sh.tsum_add (gs.mul_left L),tsum_mul_left] at major
  have finite : ∑' n, short n = partialLog A z t := by
    rw [tsum_eq_sum (s:=S) (fun n hn => by simp [short,hn])]
    exact sum_congr rfl fun n hn => if_pos hn
  rw [finite] at major
  simpa only [mass,f,g,L] using major

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.truncated_mass
