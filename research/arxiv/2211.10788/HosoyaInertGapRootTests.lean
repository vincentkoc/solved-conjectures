import HosoyaInertOrderGap

/-! Four root counts detect a prescribed pair of coindex valuations and a
target order still divisible by the auxiliary prime. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open AlmostPrimeSupport JointCoindexLaw HosoyaCoindexFibres DicksonDivisors
open HosoyaGlobalRank DicksonModels Erdos478.FrobeniusCounts
noncomputable section

def Cell (q h k : ℕ) (v : ℕ → Bool → ℕ) : Prop :=
  v h false=q^h ∧ v (h+1) false≠q^(h+1) ∧ v k true=q^k ∧ v (k+1) true=0

private theorem target_empty {q k M J : ℕ} (qp : q.Prime) (low : q^k∣J) :
    (if M.gcd (q^(k+1))∣J then M.gcd (q^(k+1)) else 0)=0 ↔
      q^(k+1)∣M ∧ ¬q^(k+1)∣J := by
  have pos : 0<q^(k+1) := pow_pos qp.pos _
  by_cases high : q^(k+1)∣M
  · rw [Nat.gcd_eq_right high]
    split_ifs <;> simp_all [qp.ne_zero]
  · have small : M.gcd (q^(k+1))∣q^k := by
      by_contra h
      have eq := Nat.eq_prime_pow_of_dvd_least_prime_pow qp h (Nat.gcd_dvd_right M (q^(k+1)))
      exact high (eq ▸ Nat.gcd_dvd_left M (q^(k+1)))
    rw [if_pos (small.trans low)]
    have := Nat.gcd_pos_of_pos_right M pos
    simp_all [qp.ne_zero]

theorem prime_cell {p q h k : ℕ} [Fact p.Prime] (big : 11<p) (qp : q.Prime) :
    Cell q h k (fun r b => primeRoots (model ℤ (q^r) b) p) ↔ Gap q h k p := by
  let I := coindex p
  let J := targetIndex p
  have ip : 0<I := Nat.div_pos (Nat.le_of_dvd (group_positive big) (order_divisors big).2) (index_rank_pos p)
  have jp : 0<J := Nat.div_pos (Nat.le_of_dvd (group_positive big) (order_divisors big).1) (traceOrder_pos _)
  have sc (r : ℕ) : primeRoots (model ℤ (q^r) false) p=q^r ↔ q^r∣I :=
    ((coindex_factor_iff big _).trans (rank_iff_full big (pow_pos qp.pos _))).symm
  have tc := (target_iff_full (n:=q^k) big (pow_pos qp.pos _)).symm
  have lower (r : ℕ) (n : ℕ) (np : 0<n) := Nat.Prime.pow_dvd_iff_le_factorization (n:=n) (k:=r) qp np.ne'
  unfold Cell
  simp only [ne_eq,sc,tc,target_model_card big (pow_pos qp.pos (k+1)),target_fibre_card big]
  change (_ ∧ _ ∧ q^k∣J ∧ _) ↔ q^(k+1)∣groupSize p ∧ I.factorization q=h ∧ J.factorization q=k
  constructor
  · rintro ⟨s,s',t,z⟩
    obtain ⟨m,t'⟩ := (target_empty qp t).mp z
    rw [lower _ _ ip] at s s'
    rw [lower _ _ jp] at t t'
    exact ⟨m,by omega,by omega⟩
  · rintro ⟨m,vs,vt⟩
    have t : q^k∣J := (lower _ _ jp).mpr vt.ge
    refine ⟨(lower _ _ ip).mpr vs.ge,fun b => ?_,t,(target_empty qp t).mpr ⟨m,fun b => ?_⟩⟩
    · have := (lower _ _ ip).mp b
      omega
    · have := (lower _ _ jp).mp b
      omega

#print axioms prime_cell
end
end Arxiv.«2211.10788».NormOrderGaps
