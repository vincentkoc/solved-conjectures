import BunyakovskyDyadicTransfer

/-! # A lower count for almost-prime polynomial values in each dyadic interval -/

open Finset Filter Real Polynomial CunninghamChain.BrunBlocks
namespace Bunyakovsky.AlmostPrimeValues

/-- Every polynomial without a fixed prime divisor has at least a constant
times X/(1+log(X+1))^d admissible inputs in (X,2X] for all sufficiently
large X. The constant is independent of the prescribed fixed prime cutoff. -/
theorem dyadic_almost_prime_count (f : ℤ[X]) (hs : SchinzelCondition {f}) :
    ∃ C : ℝ, 0<C ∧ ∀ B : ℕ, ∀ᶠ X : ℕ in atTop,
      (X:ℝ) ≤ C*(1+log (X+1))^f.natDegree *
        (goodInputs f B (582*f.natDegree+65) X).card := by
  classical
  let d := f.natDegree
  let H := 4*d^2+2*d+2
  let A := 291*d+32
  have hH : 1 < H := by dsimp [H]; omega
  have hA : 0 < A := by dsimp [A]; omega
  have hD : 4*d^2 ≤ H := by dsimp [H]; omega
  have h2 : 2*d ≤ H := by dsimp [H]; omega
  obtain ⟨b,W,hW,small,away⟩ := small_prime_progression f hs H
  let K := b+W+1
  have kpos : 0<K := by dsimp [K]; omega
  refine ⟨16*(K:ℝ)*(exp 4)^d,by positivity,?_⟩
  intro B
  obtain ⟨m,hm⟩ := exists_nat_gt (exp 4)
  let h := ∑ i ∈ f.support,(f.coeff i).natAbs
  let M := B+h+2*K+m
  filter_upwards [eventually_ge_atTop (((level H M)^A+1)*K)] with X large
  let N := X/K
  have hn : (level H M)^A+1 ≤ N := (Nat.le_div_iff_mul_le kpos).mpr large
  have npos : 0 < N := by omega
  obtain ⟨J,mz,budget,upper⟩ := level_at_cutoff hH hA (by omega : (level H M)^A ≤ N)
  let Z := level H J
  have big : exp 4 ≤ (Z:ℝ) := hm.le.trans (by exact_mod_cast (show m ≤ Z by dsimp [M] at mz; omega))
  have kZ : 2*K ≤ Z := by dsimp [M] at mz; omega
  have wN : K*N ≤ X := by simpa only [N,Nat.mul_comm K] using Nat.div_mul_le_self X K
  have room : b+W*N ≤ X := by
    apply le_trans _ wN
    have hbn := Nat.le_mul_of_pos_right b npos
    dsimp [K]; rw [Nat.add_mul,Nat.add_mul,one_mul]; omega
  have xu : X < K*(N+1) := by
    simpa only [N,Nat.mul_comm K] using (Nat.div_lt_iff_lt_mul kpos).mp (Nat.lt_succ_self (X/K))
  have scale : 2*X ≤ Z^(2*A+1) := by
    calc
      2*X ≤ 2*(K*(N+1)) := Nat.mul_le_mul_left _ xu.le
      _ = (2*K)*(N+1) := by ring
      _ ≤ Z*(Z^(2*A)) := Nat.mul_le_mul kZ upper
      _ = _ := by rw [pow_succ,mul_comm]
  let a := b+W*(X/W+1)
  let S := survivors (forbidden f a W) N H J
  have trans := dyadic_transfer f hs hW hH small away room (by omega : 0<2*A+1)
    (show B ≤ level H J by dsimp [M] at mz; omega)
    (show h ≤ level H J by dsimp [M] at mz; omega) scale
  have L : 2*A+1=582*d+65 := by dsimp [A]; omega
  rw [L] at trans
  have count := level_survivor_count (forbidden f a W) d H N J hH hD h2
    (fun p hp _ => forbidden_count f a W p hp) big budget
  have sc : (S.card:ℝ) ≤ (goodInputs f B (582*d+65) X).card := by exact_mod_cast trans
  have nx : N ≤ X := Nat.div_le_self X K
  have den : 0≤1+log ((N:ℝ)+1) := by
    have := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N] : 1 ≤ (N:ℝ)+1); linarith
  have logs : 1+log ((N:ℝ)+1) ≤ 1+log ((X:ℝ)+1) :=
    add_le_add_right (log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ nx)) _
  have nonX : 0 ≤ 1+log ((X:ℝ)+1) := den.trans logs
  have count' : (N:ℝ) ≤ 8*(exp 4*(1+log ((X:ℝ)+1)))^d*(goodInputs f B (582*d+65) X).card :=
    count.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (exp_pos _).le den) (mul_le_mul_of_nonneg_left logs (exp_pos _).le) d)
      (by norm_num)) sc (Nat.cast_nonneg _) (by positivity))
  have x2 : X ≤ (2*K)*N := by
    calc
      X ≤ K*(N+1) := xu.le
      _ ≤ K*(2*N) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  calc
    (X:ℝ) ≤ (2*(K:ℝ))*N := by exact_mod_cast x2
    _ ≤ _ := mul_le_mul_of_nonneg_left count' (by positivity : 0≤2*(K:ℝ))
    _ = _ := by rw [mul_pow]; ring

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.dyadic_almost_prime_count
