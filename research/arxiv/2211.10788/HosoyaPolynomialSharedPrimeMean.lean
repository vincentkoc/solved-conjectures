import HosoyaPolynomialJointResidues
import HosoyaPolynomialLargeDivisors

/-! Uniform first moment for distinct prime factors shared with the Hosoya
progression. The offset is free even after the averaging interval is chosen. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset Polynomial IndexDivisors

def sharedPrimes (f : ℤ[X]) (r d n : ℕ) : Finset ℕ :=
  (f.eval (n:ℤ)).natAbs.primeFactors.filter fun p => p∣lucasFibonacciSum (r+d*n)

private theorem switch_counts (f : ℤ[X]) (r d X : ℕ) (S : Finset ℕ) :
    ∑ n∈range X,(S.filter fun p => n∈jointHits f r d p X).card =
      ∑ p∈S,(jointHits f r d p X).card := by
  classical
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [←sum_filter]
  have eq : (range X).filter (fun n => n∈jointHits f r d p X)=jointHits f r d p X := by
    ext n
    simp only [jointHits,mem_filter,and_self_left]
  rw [eq]

theorem shared_prime_mean_bound (f : ℤ[X]) (fn : f≠0) (d : ℕ) (dp : 0<d) :
    ∃ C : ℝ, 0≤C ∧ ∀ r X : ℕ, 2≤X →
      (∑ n∈range X,((sharedPrimes f r d n).card:ℝ)) ≤ C*X := by
  classical
  obtain ⟨T,large⟩ := large_divisors f
  let B := max (64^2) (f.leadingCoeff.natAbs+1)
  let D : ℝ := f.natDegree
  refine ⟨(B:ℝ)+T+D*(d+2),by dsimp [D];positivity,?_⟩
  intro r X xp
  let S := (Nat.primesLE X).filter fun p => B≤p
  let hits (n : ℕ) := S.filter fun p => n∈jointHits f r d p X
  have point (n : ℕ) (hn : n∈range X) : (sharedPrimes f r d n).card ≤ B + (hits n).card + T := by
    let big := (f.eval (n:ℤ)).natAbs.primeFactors.filter (X<·)
    have sub : sharedPrimes f r d n ⊆ (range B ∪ hits n) ∪ big := by
      intro p hp
      obtain ⟨mem,hit⟩ := mem_filter.mp hp
      obtain ⟨pp,dvd,_⟩ := Nat.mem_primeFactors.mp mem
      by_cases first : p<B
      · exact mem_union_left _ (mem_union_left _ (mem_range.mpr first))
      by_cases last : X<p
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,last⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pp⟩,by omega⟩,
         mem_filter.mpr ⟨hn,Int.natCast_dvd.mpr dvd,hit⟩⟩))
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
      (by simpa using card_union_le (range B) (hits n)) (large X n xp (mem_range.mp hn))))
  have spec (p : ℕ) (hp : p∈S) : p.Prime ∧ 64^2≤p ∧ f.leadingCoeff.natAbs<p := by
    obtain ⟨mem,gt⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp mem).2,(le_max_left ..).trans gt,(le_max_right ..).trans gt⟩
  have mass : ∑ p∈S,rankWeight p ≤ 1 :=
    (reciprocal_rank_tail (K:=64) (by decide) S (fun p hp => ⟨(spec p hp).1,(spec p hp).2.1⟩)).trans (by norm_num)
  have sc : S.card≤X+1 := by
    apply (card_le_card (show S ⊆ range (X+1) from fun p hp => mem_range.mpr
      (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1))).trans
    simp
  have total : ∑ n∈range X,((hits n).card:ℝ) ≤ D*((d:ℝ)+2)*X := by
    have sw : ∑ n∈range X,((hits n).card:ℝ) = ∑ p∈S,((jointHits f r d p X).card:ℝ) := by
      exact_mod_cast switch_counts f r d X S
    rw [sw]
    calc
      _ ≤ ∑ p∈S,D*((d:ℝ)*X*rankWeight p+1) := sum_le_sum fun p hp =>
        joint_hits_bound fn (spec p hp).1 (by have := (spec p hp).2.1;omega) (spec p hp).2.2 r d X dp
      _ = D*((d:ℝ)*X*(∑ p∈S,rankWeight p)+S.card) := by rw [←mul_sum,sum_add_distrib,←mul_sum];simp
      _ ≤ _ := by
        have cs : (S.card:ℝ)≤2*X := by exact_mod_cast (by omega : S.card≤2*X)
        have ms : (d:ℝ)*X*(∑ p∈S,rankWeight p) ≤ (d:ℝ)*X := by simpa using mul_le_mul_of_nonneg_left mass (by positivity : 0≤(d:ℝ)*X)
        have := mul_le_mul_of_nonneg_left (add_le_add ms cs) (show 0≤D by dsimp [D];positivity)
        linarith
  calc
    _ ≤ ∑ n∈range X,((B:ℝ)+(hits n).card+T) := sum_le_sum fun n hn => by exact_mod_cast point n hn
    _ = (X:ℝ)*B+(∑ n∈range X,((hits n).card:ℝ))+X*T := by simp [sum_add_distrib]
    _ ≤ _ := by linarith

#print axioms shared_prime_mean_bound
end Arxiv.«2211.10788».PolynomialEscape
