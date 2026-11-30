import Green39PowerSliceSizes
import Green39PairFactorialScales

/-! # Superpolynomial control of the largest off-diagonal sum count on sparse power slices -/

open Real Filter Topology Green39PowerSliceSizes Green39TypicalPairMaximum Green39MaximumOffDiagonalSums
open Green39TripleEntropy Green39SparseSumFibres Green39IndependentSliceProbability
open scoped Classical

namespace Green39PowerPairMaximum

theorem rare {θ R : ℝ} (tp : 0<θ) (half : θ≤1/2) (rp : 0<R) :
    ∀ᶠ N : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], Fintype.card G=N →
      chance (fun A : Finset G => ¬sparse A (2*levels (count (1-θ) N))) (count θ N) ≤ exp (-R*log N) := by
  have qp : 0<1-θ := by linarith
  have ht := Green39PowerSliceSizes.grows qp
  have top : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sizes tp half,ht.eventually (Green39PairFactorialScales.grows (3*(R+1)) (by positivity)),
    ht.eventually (top.eventually_ge_atTop (1:ℝ)),top.eventually_ge_atTop (1:ℝ),
    top.eventually (polynomial_domination (C:=21) tp (by norm_num) 1)] with N g fac zh zz lar
  intro G _ _ eq
  let k := count θ N
  let h := count (1-θ) N
  let z := log (N:ℝ)
  have two := g.order
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have zp : 0<z := zero_lt_one.trans_le zz
  have hp : 0<(h:ℝ) := by exact_mod_cast g.sample_pos.trans_le g.sample_le_test
  have xlow : (N:ℝ)^θ < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have ex : (N:ℝ)^θ=exp (θ*z) := by unfold z;rw [rpow_def_of_pos nn,mul_comm]
  have many : 21*z ≤ (N:ℝ)^θ := by simpa only [pow_one,ex] using lar
  have level := level_cost (k:=h) zh
  have zsmall : log (h:ℝ)≤z := g.upper_log.trans (by nlinarith only [mul_nonneg tp.le zp.le])
  have fits : 2*levels h ≤ k := by
    exact_mod_cast (show ((2*levels h:ℕ):ℝ) ≤ k by linarith only [level,zsmall,many,xlow,zz])
  have sq : k^2≤Fintype.card G := by rw [eq,pow_two];exact (Nat.mul_le_mul_left k g.sample_le_test).trans g.volume
  have kp : 1≤k := g.sample_pos
  have kn := (Nat.le_mul_of_pos_left k (g.sample_pos.trans_le g.sample_le_test)).trans (by simpa [Nat.mul_comm] using g.volume)
  have tail := factorial_tail (G:=G) (eq ▸ kn) sq fits
  rw [eq] at tail
  apply tail.trans
  apply (div_le_iff₀ (show 0<((levels h).factorial:ℝ) by positivity)).mpr
  have saved : exp ((R+1)*z) ≤ ((levels h).factorial:ℝ) := by
    apply le_trans _ fac
    rw [rpow_def_of_pos hp]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left g.lower_log (show 0≤R+1 by positivity)]
  calc
    (N:ℝ) = exp (-R*z)*exp ((R+1)*z) := by rw [←exp_add,show -R*z+(R+1)*z=z by ring,exp_log nn]
    _ ≤ _ := mul_le_mul_of_nonneg_left saved (exp_pos _).le

#print axioms rare

end Green39PowerPairMaximum
