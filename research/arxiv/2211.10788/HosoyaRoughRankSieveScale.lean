import HosoyaRoughRankPrimeMass

/-! Parameters for the shifted-prime sieve on the rank side. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset

def sieveLevel (h : ℕ) : ℕ := 2^(512*h)
def radius (h : ℕ) : ℕ := ((sieveLevel h)^4)^4
def valueLimit (h : ℕ) : ℕ := h*(radius h)^2
def eligibleRanks (h : ℕ) := rankPrimes (radius h) (valueLimit h)

theorem radius_power (h : ℕ) : radius h=2^(8192*h) := by
  unfold radius sieveLevel
  rw [←pow_mul,←pow_mul]
  congr 1
  omega

theorem sieve_level_parameters {h : ℕ} (hh : 2≤h) :
    1<sieveLevel h ∧ sieveLevel h<radius h ∧
    256*(h:ℝ) ≤ Real.log ((sieveLevel h:ℝ)+1) := by
  have pos : 1<sieveLevel h := Nat.one_lt_pow (by omega : 512*h≠0) (by decide)
  have grow : sieveLevel h<radius h := by
    rw [radius_power,sieveLevel]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  refine ⟨pos,grow,?_⟩
  have lg : (1/2:ℝ)<Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hz : 0<((sieveLevel h:ℕ):ℝ) := by exact_mod_cast (by omega : 0<sieveLevel h)
  calc
    256*(h:ℝ) ≤ (512*(h:ℝ))*Real.log 2 := by nlinarith [mul_le_mul_of_nonneg_left lg.le (show 0≤(h:ℝ) by positivity)]
    _ = Real.log (sieveLevel h:ℝ) := by simp [sieveLevel,Real.log_pow]
    _ ≤ _ := Real.log_le_log hz (by linarith)

private theorem limit_quotient (h : ℕ) : valueLimit h/radius h=h*radius h := by
  have pos : 0<radius h := by rw [radius_power]; positivity
  rw [valueLimit,pow_two,←Nat.mul_assoc,Nat.mul_div_cancel _ pos]

/-- Each rank prime excludes at most one quarter of its residue classes even before
choosing just one representative class for each prime divisor of a sequence value. -/
theorem local_rank_quarter {h q : ℕ} (hh : 2≤h) (hq : q∈eligibleRanks h) :
    4*(rankCandidates (sieveLevel h) (valueLimit h) (radius h) q).card ≤ q := by
  obtain ⟨hz,zR,loglo⟩ := sieve_level_parameters hh
  obtain ⟨interval,prime⟩ := mem_filter.mp hq
  have Rq := (mem_Ioc.mp interval).1
  have Rpos : 0<radius h := by omega
  let N := valueLimit h/q+radius h+1
  have upper := shifted_candidates_count (N:=N) hz prime (by omega)
    (show ((sieveLevel h)^4)^4 ≤ N from Nat.le_succ_of_le (Nat.le_add_left _ _))
  let C := (rankCandidates (sieveLevel h) (valueLimit h) (radius h) q).card
  change (C:ℝ)*Real.log ((sieveLevel h:ℝ)+1) ≤ 24*N at upper
  have nn := Nat.div_le_div_left (a:=valueLimit h) Rq.le Rpos
  rw [limit_quotient] at nn
  have nbound : N≤(h+2)*q := by
    dsimp [N]
    have hmul := Nat.mul_le_mul_left h Rq.le
    rw [Nat.add_mul]
    omega
  have hh' : 2≤(h:ℝ) := by exact_mod_cast hh
  have hqp : 0≤(q:ℝ) := by positivity
  have Nbound : (N:ℝ)≤((h:ℝ)+2)*q := by exact_mod_cast nbound
  have result : 4*(C:ℝ) ≤ q := by
    apply le_of_mul_le_mul_right (a:=(h:ℝ)) _ (by linarith)
    nlinarith only [upper,mul_le_mul_of_nonneg_left loglo (show 0≤(C:ℝ) by positivity),
      Nbound,mul_le_mul_of_nonneg_right hh' hqp]
  exact_mod_cast result

/-- The sum of local upper bounds, in units of the corresponding rank primes, is
at most 100 times the radius divided by the level parameter. -/
theorem total_rank_mass {h : ℕ} (hh : 2≤h) :
    (∑ q∈eligibleRanks h,rankMass (sieveLevel h) (valueLimit h) (radius h) q)*(h:ℝ) ≤
      100*radius h := by
  let R := radius h
  let Y := valueLimit h
  let z := sieveLevel h
  let L := Real.log ((z:ℝ)+1)
  let n := 8193*h
  obtain ⟨hz,zR,loglo⟩ := sieve_level_parameters hh
  have Rpos : 0<R := by dsimp [R];rw [radius_power];positivity
  have Yle : Y≤2^n*R := by
    change h*R^2≤2^(8193*h)*R
    rw [pow_two,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [show 8193*h=h+8192*h by omega,pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (radius_power h).le
  have sub : eligibleRanks h ⊆ rankPrimes R (2^n*R) := by
    intro q hq
    obtain ⟨mem,pr⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi.trans Yle⟩,pr⟩
  have non (q : ℕ) : 0≤rankMass z Y R q := by unfold rankMass;positivity
  let S := ∑ q∈eligibleRanks h,rankMass z Y R q
  have Sp : 0≤S := sum_nonneg fun q _ => non q
  have mass := rank_mass_dyadic (Y:=Y) hz zR.le (show ((sieveLevel h)^4)^4≤R from le_rfl) n
  have Sbound := mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (f:=rankMass z Y R) sub (fun q _ _ => non q)) (sq_nonneg L)
  change S*L^2 ≤ _ at Sbound
  have endpos : (0:ℝ)≤(Y/(2^n*R):ℕ) := by positivity
  have quotient : Y/R=h*R := limit_quotient h
  change _ + 576*((Y/(2^n*R):ℕ):ℝ) ≤ 576*((Y/R:ℕ):ℝ)+288*(n:ℝ)*((R:ℝ)+1) at mass
  rw [quotient] at mass
  have hR : (1:ℝ)≤R := by exact_mod_cast Rpos
  have hr := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α:=ℝ) h)
  have hp : (0:ℝ)<h := by exact_mod_cast (by omega : 0<h)
  have scale : (256*(h:ℝ))^2 ≤ L^2 := pow_le_pow_left₀ (by positivity) loglo 2
  have lower := mul_le_mul_of_nonneg_left scale Sp
  dsimp [n] at mass
  push_cast at mass
  change S*(h:ℝ) ≤ 100*R
  apply le_of_mul_le_mul_right (a:=(h:ℝ)) _ hp
  nlinarith only [lower,Sbound,mass,endpos,hr]

#print axioms total_rank_mass

#print axioms sieve_level_parameters
#print axioms radius_power
#print axioms local_rank_quarter
end Arxiv.«2211.10788».NeighborRoughGaps
