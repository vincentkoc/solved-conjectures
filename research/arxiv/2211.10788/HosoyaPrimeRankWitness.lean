import HosoyaPrimeMeanWitness
import HosoyaCoindexSourceTests
import HosoyaOddRankProgressions
import HosoyaOddIndexPrimeSeparation

/-! Prime moduli that read any prescribed odd prime power from the Fibonacci rank. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation
open HosoyaCoindexFibres HosoyaGlobalRank DicksonDivisors DicksonModels OddHosoyaAction
open Erdos478 Erdos478.RootMoments Erdos478.FrobeniusCounts Filter Topology
open scoped Classical
noncomputable section

private theorem coindex_mean (A : PrimeAverage) {n : ℕ} (odd : Odd n) :
    Tendsto (fun X => A.avg X (indicator (coindexEvent n false))) atTop
      (𝓝 (1/((n:ℝ)*n.totient))) := by
  let : NeZero n := ⟨odd.pos.ne'⟩
  have base := root_count_mean A odd (statistic n false)
  rw [affine_probability] at base
  apply CollisionLaw.mean_of_change A (b:=fun p => statistic n false
    (fun b => primeRoots (model ℤ n b) p)) 11 _ base
  intro p large pr
  let : Fact p.Prime := ⟨pr⟩
  exact event_weight large odd.pos false

theorem prime_with_rank_power {q : ℕ} (prime : q.Prime) (odd : Odd q) (k B : ℕ) :
    ∃ p>B, ∃ hp : p.Prime, 11<p ∧ IsSquare (5:ZMod p) ∧ ¬IsSquare (11:ZMod p) ∧
      q^k∣@fibonacciStepRank p 1 ⟨hp.ne_zero⟩ := by
  let n := testLevel q k
  let D := rankProgression q k
  have on : Odd n := odd.pow
  have od : Odd D := (by decide : Odd 55).mul (odd.pow.mul on)
  have cop : D.Coprime 4 := by
    change D.Coprime (2^2)
    exact od.coprime_two_left.symm.pow_right _
  have tot : (4*D).totient=2*D.totient := by
    rw [Nat.totient_mul cop.symm];rfl
  have budget : 2*(D.totient:ℝ)<(n:ℝ)*n.totient := by
    exact_mod_cast rank_progression_budget prime k
  have dp : (0:ℝ)<D.totient := by exact_mod_cast Nat.totient_pos.mpr od.pos
  have delta := one_div_lt_one_div_of_lt (show (0:ℝ)<2*D.totient by positivity) budget
  have double : 1/(2*(D.totient:ℝ))+1/(2*D.totient)=1/D.totient := by
    field_simp
    ring
  have gap : (1:ℝ)/(4*D).totient+1/((n:ℝ)*n.totient)<1/D.totient := by
    rw [tot,Nat.cast_mul,Nat.cast_ofNat,←double]
    linarith only [delta]
  obtain ⟨p,big,pr,yes,no,bad⟩ := prime_outside_two mertensAverage _ _ _
    (progression_mean _ od.pos) (progression_mean _ (mul_pos (by decide : 0<4) od.pos))
    (coindex_mean _ on) gap (max B 11)
  let : Fact p.Prime := ⟨pr⟩
  have large : 11<p := by omega
  have signs := progression_signs large od (dvd_mul_right ..) yes no
  have rd := split_rank large signs.1
  have prod : fibonacciStepRank p 1*coindex p=p-1 := by
    simp only [coindex,if_pos rd]
    rw [Nat.mul_comm,Nat.div_mul_cancel rd]
  have missing : ¬n∣coindex p := by
    intro h
    exact bad ⟨large,(coindex_factor_iff large n).mp h,by simp⟩
  have power : q^(k+(k+8))∣fibonacciStepRank p 1*coindex p := by
    rw [prod,pow_add]
    exact (dvd_mul_left (q^k*n) 55).trans yes
  have pp : 0<fibonacciStepRank p 1*coindex p := by omega
  exact ⟨p,by omega,pr,large,signs.1,signs.2,reserve_rank_power prime
    (fun h => by simp [h] at pp) (fun h => by simp [h] at pp) power missing⟩

#print axioms prime_with_rank_power
end
end Arxiv.«2211.10788».PrimeIndexSeparation
