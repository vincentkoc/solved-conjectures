import HosoyaRoughAffinePrimeCounts

/-! Sum the two shifted-prime estimates with the reciprocal rank-prime weight. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset

def rankCandidates (z Y R q : ℕ) := shiftedCandidates z q (Y/q+R+1)
noncomputable def rankMass (z Y R q : ℕ) : ℝ := ((rankCandidates z Y R q).card:ℝ)/q

/-- The number of shifted prime values and the number of rank primes each supply
one logarithm in the estimate on a dyadic band. -/
theorem rank_mass_band {z Y R W : ℕ} (hz : 1<z) (zR : z≤R) (RW : R≤W)
    (hR : (z^4)^4 ≤ R) :
    (∑ q∈primeBand W,rankMass z Y R q)*(Real.log ((z:ℝ)+1))^2 ≤
      288*(Y/W+R+1:ℕ) := by
  let L := Real.log ((z:ℝ)+1)
  let N := Y/W+R+1
  have perm : 0≤L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) z])
  have Wp : 0<W := by omega
  have Wpos : 0<(W:ℝ) := by exact_mod_cast Wp
  have each (q : ℕ) (hq : q∈primeBand W) : rankMass z Y R q*W*L ≤ 24*N := by
    obtain ⟨h,pr⟩ := mem_filter.mp hq
    have large := (mem_Ioc.mp h).1
    have pos : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
    have card := shifted_candidates_count (N:=Y/q+R+1) hz pr (by omega) (hR.trans (Nat.le_succ_of_le (Nat.le_add_left R (Y/q))))
    have nle : Y/q+R+1≤N := by
      have hd := Nat.div_le_div_left (a:=Y) large.le Wp
      dsimp [N];omega
    have squeeze : rankMass z Y R q*W ≤ (rankCandidates z Y R q).card := by
      unfold rankMass
      calc
        _ ≤ ((rankCandidates z Y R q).card:ℝ)/q*q :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr large.le) (by positivity)
        _ = _ := div_mul_cancel₀ _ pos.ne'
    exact ((mul_le_mul_of_nonneg_right squeeze perm).trans card).trans
      (by exact_mod_cast Nat.mul_le_mul_left 24 nle)
  have mass := sum_le_sum (s:=primeBand W) each
  simp only [←sum_mul,sum_const,nsmul_eq_mul] at mass
  have primes := prime_band_count hz (zR.trans RW) (hR.trans RW)
  change ((primeBand W).card:ℝ)*L ≤ 12*W at primes
  apply le_of_mul_le_mul_right (a:=(W:ℝ)) _ Wpos
  change (∑ q∈primeBand W,rankMass z Y R q)*L^2*W ≤ 288*(N:ℝ)*W
  nlinarith only [mul_le_mul_of_nonneg_right mass perm,
    mul_le_mul_of_nonneg_right primes (show 0 ≤ 24*(N:ℝ) by positivity)]

def rankPrimes (R T : ℕ) := (Ioc R T).filter Nat.Prime

/-- Summing the band bounds telescopes even with integer quotients, since doubling the
right endpoint at least halves the quotient. -/
theorem rank_mass_dyadic {z Y R : ℕ} (hz : 1<z) (zR : z≤R) (hR : (z^4)^4 ≤ R) (n : ℕ) :
    (∑ q∈rankPrimes R (2^n*R),rankMass z Y R q)*(Real.log ((z:ℝ)+1))^2 +
        576*(Y/(2^n*R):ℕ) ≤ 576*(Y/R:ℕ)+288*(n:ℝ)*(R+1) := by
  induction n with
  | zero => simp [rankPrimes]
  | succ n ih =>
    let W := 2^n*R
    have RW : R≤W := Nat.le_mul_of_pos_left R (by positivity)
    have edge : 2^(n+1)*R=2*W := by dsimp [W];rw [pow_succ'];ring
    have parts : rankPrimes R (2*W)=rankPrimes R W ∪ primeBand W := by
      unfold rankPrimes primeBand
      rw [←Ioc_union_Ioc_eq_Ioc RW (show W≤2*W by omega),filter_union]
    have dis : Disjoint (rankPrimes R W) (primeBand W) := by
      exact disjoint_left.mpr fun q h h' => by
        have lo := (mem_Ioc.mp (mem_filter.mp h').1).1
        have hi := (mem_Ioc.mp (mem_filter.mp h).1).2
        omega
    have half : 2*(Y/(2*W))≤Y/W := by
      rw [Nat.mul_comm 2 W,←Nat.div_div_eq_div_mul,Nat.mul_comm]
      exact Nat.div_mul_le_self ..
    have realhalf : 2*((Y/(2*W):ℕ):ℝ) ≤ ((Y/W:ℕ):ℝ) := by exact_mod_cast half
    have step := rank_mass_band (Y:=Y) hz zR RW hR
    change (∑ q∈rankPrimes R W,rankMass z Y R q)*_ + 576*(Y/W:ℕ) ≤ _ at ih
    rw [edge,parts,sum_union dis,add_mul]
    simp only [Nat.cast_succ,Nat.cast_add] at step ⊢
    linarith only [ih,step,realhalf]

#print axioms rank_mass_dyadic

#print axioms rank_mass_band
end Arxiv.«2211.10788».NeighborRoughGaps
