import HosoyaSplitCoindexEquivalence
import HosoyaSplitFiniteDivisorUpper

/-! A failed split test outside a fixed box has either a large source
prime factor or a high prime power at one of the selected conductors. -/
namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset Filter PrimaryObstructions DicksonDivisors
open scoped Classical
noncomputable section

theorem missing_power {U V : ℕ} (up : 0<U) (vp : 0<V) (no : ¬U∣V) :
    ∃ q : Nat.Primes, ∃ e, 0<e ∧ q.val^e∣U ∧ ¬q.val^e∣V := by
  have neg := mt (Nat.factorization_le_iff_dvd up.ne' vp.ne').mp no
  obtain ⟨q,hn⟩ := not_forall.mp (show ¬∀ q,U.factorization q≤V.factorization q from neg)
  have gt := Nat.lt_of_not_ge hn
  have prime : q.Prime := by
    by_contra np
    rw [Nat.factorization_eq_zero_of_not_prime U np] at gt
    omega
  exact ⟨⟨q,prime⟩,V.factorization q+1,Nat.succ_pos _,(prime.pow_dvd_iff_le_factorization up.ne').mpr gt,
    fun dv => (Nat.not_succ_le_self _) ((prime.pow_dvd_iff_le_factorization vp.ne').mp dv)⟩

theorem box_escape {p : ℕ} [Fact p.Prime] (S : Finset Nat.Primes) (k : ℕ) (big : threshold S k<p)
    (pass : sifted S k p) (miss : ¬splitDivisor p) :
    IsSquare (5:ZMod p) ∧ ((∃ q : Nat.Primes, q∉S ∧ q.val∣coindex p) ∨
      ∃ q∈S, q.val^(k+1)∣coindex p) := by
  have ones := pass.resolve_left (Nat.not_le_of_gt big)
  have split : IsSquare (5:ZMod p) := by
    by_contra ns
    rw [nonsplit_box S ns big] at ones
    norm_num at ones
  have high : 11<p := (le_max_left ..).trans_lt big
  obtain ⟨L⟩ := exists_logs high split
  refine ⟨split,?_⟩
  have gone : ¬(p-1).gcd L.a ∣ (p-1).gcd L.b :=
    fun d => miss ⟨split,Or.inl ((L.divisor_iff high).mpr d)⟩
  have good : ∀ l : S, passes (prime S l) k ((p-1).gcd L.a) ((p-1).gcd L.b) := by
    by_contra h
    rw [split_box S L big,if_neg h] at ones
    norm_num at ones
  obtain ⟨q,e,ep,d,v⟩ := missing_power (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega)) gone
  by_cases sel : q∈S
  · right
    have above : k<e := lt_of_not_ge fun le => v (good ⟨q,sel⟩ e le d)
    exact ⟨q,sel,(L.coindex_eq high).symm ▸ (pow_dvd_pow q.val above).trans d⟩
  · left
    exact ⟨q,sel,(L.coindex_eq high).symm ▸ ((dvd_pow_self q.val ep.ne').trans d)⟩

#print axioms missing_power
#print axioms box_escape
end
end Arxiv.«2211.10788».HosoyaSplitDensity
