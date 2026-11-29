import HosoyaRoughSmoothRanks

/-! The logarithm of the return step grows at most linearly in the rank-prime radius. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset

private theorem small_prime_count {z R : ℕ} (hz : 1<z) (hR : (z^4)^4≤R) :
    (R.primesLE.card:ℝ)*Real.log ((z:ℝ)+1) ≤ 26*R := by
  let L := Real.log ((z:ℝ)+1)
  let A := progressionPrimes z 0 1 (R+1)
  have sift := progression_prime_count (A:=0) (W:=1) hz (hR.trans (Nat.le_succ R))
    (fun p hp => (Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1).not_dvd_one)
  have sub : R.primesLE ⊆ range (z+1) ∪ A := by
    intro p hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    by_cases sm : p≤z
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using And.intro (by omega : z<p) prime⟩)
  have size := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at size
  have pos : 0≤L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) z])
  have lu : L≤z := by
    have := Real.log_le_sub_one_of_pos (show 0<(z:ℝ)+1 by positivity)
    dsimp [L];linarith
  have pow : z^2≤R := by
    apply le_trans _ hR
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have pw : (z:ℝ)^2≤R := by exact_mod_cast pow
  have z1 : (1:ℝ)≤z := by exact_mod_cast (by omega : 1≤z)
  have R1 : (1:ℝ)≤R := by have nr : 1≤z^2 := Nat.one_le_pow _ _ (by omega);exact_mod_cast nr.trans pow
  have size' : (R.primesLE.card:ℝ)≤(z:ℝ)+1+A.card := by exact_mod_cast size
  change (A.card:ℝ)*L ≤ 12*((R+1:ℕ):ℝ) at sift
  push_cast at sift
  change (R.primesLE.card:ℝ)*L ≤ 26*R
  nlinarith only [sift,mul_le_mul_of_nonneg_right size' pos,
    mul_le_mul_of_nonneg_left lu (show 0≤(z:ℝ)+1 by positivity),pw,R1,
    mul_le_mul_of_nonneg_right z1 (show 0≤(z:ℝ) by positivity)]

theorem return_step_log {h : ℕ} (hh : 2≤h) :
    Real.log (returnStep (valueLimit h) (radius h):ℝ) ≤ 1300*radius h := by
  let z := sieveLevel h
  let R := radius h
  let Y := valueLimit h
  let S := RoughReturns.smoothPart Y R
  let L := Real.log ((z:ℝ)+1)
  obtain ⟨zp,zR,_⟩ := sieve_level_parameters hh
  have rpos : 0<R := by dsimp [R];rw [radius_power];positivity
  have hR : h≤R := by
    change h≤radius h
    rw [radius_power]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have Ypos : 0<Y := Nat.mul_pos (by omega) (pow_pos rpos _)
  have Sp : 0<S := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have cap : S≤Y^R.primesLE.card := by
    calc
      _ ≤ ∏ _p∈R.primesLE,Y := prod_le_prod' fun p _ => Nat.pow_log_le_self p Ypos.ne'
      _ = _ := by simp
  have Zpos : 0<(z:ℝ) := by exact_mod_cast (show 0<z from lt_trans Nat.zero_lt_one zp)
  have Rpow : R=z^16 := by dsimp [R,radius,z];rw [←pow_mul]
  have Ycap : Y≤z^48 := by
    change h*R^2≤_
    calc
      _ ≤ R*R^2 := Nat.mul_le_mul_right _ hR
      _ = z^48 := by rw [Rpow,←pow_succ',←pow_mul]
  have logY : Real.log (Y:ℝ) ≤ 48*L := by
    have l := Real.log_le_log (by exact_mod_cast Ypos : 0<(Y:ℝ)) (Nat.cast_le.mpr Ycap)
    rw [Nat.cast_pow,Real.log_pow] at l
    have up := Real.log_le_log Zpos (show (z:ℝ)≤z+1 by linarith)
    dsimp [L];norm_num at l;linarith
  have logS := Real.log_le_log (by exact_mod_cast Sp : 0<(S:ℝ)) (Nat.cast_le.mpr cap)
  rw [Nat.cast_pow,Real.log_pow] at logS
  have count := small_prime_count (R:=R) zp (show (z^4)^4≤R from le_rfl)
  change (R.primesLE.card:ℝ)*L≤26*R at count
  have log24 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<24)
  change Real.log ((24*S:ℕ):ℝ) ≤ 1300*R
  rw [Nat.cast_mul,Real.log_mul (by norm_num) (by positivity)]
  push_cast
  have r1 : (1:ℝ)≤R := by exact_mod_cast rpos
  nlinarith only [logS,log24,r1,count,
    mul_le_mul_of_nonneg_left logY (Nat.cast_nonneg (α:=ℝ) R.primesLE.card)]

#print axioms return_step_log
end Arxiv.«2211.10788».NeighborRoughGaps
