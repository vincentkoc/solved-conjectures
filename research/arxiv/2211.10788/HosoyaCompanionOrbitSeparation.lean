import HosoyaCompanionNormDefect
import HosoyaOddRankProgressions

/-! A single residue class of prime moduli separates the two integral companion orbits. -/
namespace Arxiv.«2211.10788».CompanionPrimeTests
open PrimeObstruction PrimeIndexSeparation

theorem lower_misses {p j : ℕ} (pr : p.Prime) (large : 22<p) (tag : p%220=111) :
    ¬hit p (lowerNeighborAtAddTwo j) (lowerNeighborAtAddTwo (j+1)) := by
  let : Fact p.Prime := ⟨pr⟩
  have div : 55∣p-1 := by omega
  have no : ¬4*55∣p-1 := by omega
  obtain ⟨s5,s11⟩ := progression_signs (by omega : 11<p) (by decide : Odd 55) (dvd_refl _) div no
  have sm : ¬IsSquare (-1:ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have nz : (22:ZMod p)≠0 := by
    exact_mod_cast fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<22) large) ((ZMod.natCast_eq_zero_iff 22 p).mp h)
  rintro ⟨n,f,g⟩
  have eq := norm_cast f g
  rw [lower_norm] at eq
  push_cast at eq
  rcases Nat.even_or_odd n with en|on <;> rcases Nat.even_or_odd j with ej|oj
  · obtain ⟨i,hi⟩ := en
    obtain ⟨k,hk⟩ := ej
    apply even_diagonals_disjoint pr s5 sm s11 i k
    simpa only [show 2*i=n by omega,show 2*k=j by omega] using f
  · rw [oj.neg_one_pow,en.neg_one_pow] at eq
    exact nz (by linear_combination -eq)
  · rw [ej.neg_one_pow,on.neg_one_pow] at eq
    exact nz (by linear_combination eq)
  · obtain ⟨i,hi⟩ := on
    obtain ⟨k,hk⟩ := oj
    apply even_diagonals_disjoint pr s5 sm s11 (i+1) (k+1)
    simpa only [show 2*(i+1)=n+1 by omega,show 2*(k+1)=j+1 by omega] using g

theorem detect_zero_defect {p a b : ℕ} (pr : p.Prime) (large : 22<p) (tag : p%220=111)
    (inc : a<b) (zero : defect a b=0) (matchPair : hit p a b) : genuine a b := by
  rcases (increasing_norm_pair_iff inc).mp (zero_defect.mp zero) with upper|⟨j,rfl,rfl⟩
  · exact upper
  · exact (lower_misses pr large tag matchPair).elim

#print axioms lower_misses
#print axioms detect_zero_defect
end Arxiv.«2211.10788».CompanionPrimeTests
