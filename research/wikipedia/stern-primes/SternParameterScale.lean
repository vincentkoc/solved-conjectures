import SternSieveBlocks

/-! # Selecting an almost-prime sieve level inside each Stern interval -/

open CunninghamChain.BrunBlocks
namespace SternPrime.QuadraticSieve

def height (q : ℕ) := (q/144).sqrt

theorem height_bounds (q : ℕ) : 144*(height q)^2 ≤ q ∧ q < 144*(height q+1)^2 := by
  constructor
  · have h := (Nat.le_div_iff_mul_le (by decide : 0<144)).mp (Nat.sqrt_le' (q/144))
    simpa only [Nat.mul_comm 144,height] using h
  · have h := (Nat.div_lt_iff_lt_mul (by decide : 0<144)).mp (Nat.lt_succ_sqrt' (q/144))
    simpa [height,Nat.mul_comm] using h

theorem level_interval {N : ℕ} (hn : 4^1024 ≤ N) :
    ∃ J, (level 4 J)^1024 ≤ N ∧ N<(level 4 J)^2048 := by
  let P (j : ℕ) := N < (level 4 j)^1024
  have existsP : ∃ j, P j := by
    refine ⟨N+1,?_⟩
    have a := Nat.lt_two_pow_self (n:=N+1)
    have b := (Nat.lt_two_pow_self (n:=2^(N+1))).le.trans
      (Nat.pow_le_pow_left (by decide : 2≤4) (2^(N+1)))
    have grow : level 4 (N+1) ≤ (level 4 (N+1))^1024 := Nat.le_self_pow (by decide) _
    exact (Nat.lt_succ_self N).trans ((a.trans_le b).trans_le grow)
  have h := Nat.find_spec existsP
  cases eq : Nat.find existsP with
  | zero => rw [eq] at h; exact (not_lt_of_ge hn h).elim
  | succ j =>
    refine ⟨j,le_of_not_gt (Nat.find_min existsP (by omega : j < Nat.find existsP)),?_⟩
    rw [eq] at h
    have double : level 4 (j+1) = (level 4 j)^2 := by
      simp only [level,pow_succ (2:ℕ) j,pow_mul]
    change N < (level 4 (j+1))^1024 at h
    rw [double,← pow_mul] at h
    exact h

set_option maxRecDepth 8000 in
theorem parameter_scale {q : ℕ} (large : 144*(4^1024)^2≤q) :
    ∃ J, (level 4 J)^1024 ≤ height q ∧ q<(level 4 J)^4100 := by
  have aux : (4^1024)^2*144 ≤ q := (Nat.mul_comm _ _).le.trans large
  have hn : 4^1024 ≤ height q := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by decide : 0<144)).mpr aux)
  obtain ⟨J,hN,upper⟩ := level_interval hn
  let Z := level 4 J
  have z4 : 4 ≤ Z := (level_mono (H:=4) (by decide)) (Nat.zero_le J)
  have zc : 144 ≤ Z^4 := (by decide : 144≤4^4).trans (Nat.pow_le_pow_left z4 _)
  have qh := (height_bounds q).2
  refine ⟨J,hN,qh.trans_le ?_⟩
  have b := Nat.mul_le_mul zc (Nat.pow_le_pow_left (Nat.succ_le_of_lt upper) 2)
  calc
    _ ≤ Z^4*(Z^2048)^2 := b
    _ = Z^4100 := by rw [← pow_mul,← pow_add]

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.height_bounds
#print axioms SternPrime.QuadraticSieve.level_interval
#print axioms SternPrime.QuadraticSieve.parameter_scale
