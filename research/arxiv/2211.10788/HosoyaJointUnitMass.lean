import HosoyaJointUnitSieve

/-! A lower bound for any finite set of translated unit conditions. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Real IndexDivisors
noncomputable section

theorem allowed_totient (C S : Finset ℕ) (ne : C.Nonempty) (pr : ∀ q∈S,q.Prime ∧ C.card<q) :
    (((S.prod id).totient:ℝ)/(S.prod id))^(C.card^2) ≤ ((allowed C (S.prod id)).card:ℝ)/(S.prod id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [allowed]
  | @insert p S no ih =>
    let N := S.prod id
    have old (q : ℕ) (hq : q∈S) := pr q (mem_insert_of_mem hq)
    obtain ⟨pp,gap⟩ := pr p (mem_insert_self ..)
    have np : 0<N := prod_pos fun q hq => (old q hq).1.pos
    have rp : 0<(p:ℝ) := by exact_mod_cast pp.pos
    have co : p.Coprime N := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes pp (old q hq).1).mpr (fun eq => no (eq ▸ hq))
    have one : ((p.totient:ℝ)/p)^(C.card^2)≤((allowed C p).card:ℝ)/p := by
      rw [Nat.totient_prime pp,Nat.cast_sub pp.pos,Nat.cast_one]
      apply (single_euler_bound (card_pos.mpr ne) gap).trans
      apply div_le_div_of_nonneg_right _ rp.le
      have n := Nat.cast_le (α:=ℝ).mpr (allowed_prime C pp)
      rwa [Nat.cast_sub gap.le] at n
    rw [prod_insert no,id_eq]
    change ((((p*N).totient:ℝ)/(p*N:ℕ))^(C.card^2))≤((allowed C (p*N)).card:ℝ)/(p*N:ℕ)
    rw [Nat.totient_mul co,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,mul_pow]
    calc
      _ ≤ (((allowed C p).card:ℝ)/p)*(((allowed C N).card:ℝ)/N) :=
        mul_le_mul one (ih old) (by positivity) (by positivity)
      _ = (((allowed C p).card*(allowed C N).card:ℕ):ℝ)/(p*N:ℝ) := by push_cast;ring
      _ ≤ _ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (allowed_product C pp.pos np co)) (by positivity)

theorem rough_allowed_lower :
    ∀ᶠ Y : ℕ in atTop,∀ (C : Finset ℕ) (A : ℕ), C.Nonempty → (∀ q : ℕ,q.Prime → q≤C.card → q∣A) →
    (1/(2*exp 4*log Y))^(C.card^2)≤((allowed C (roughProduct A Y)).card:ℝ)/(roughProduct A Y) := by
  filter_upwards [rough_totient_log_lower,eventually_ge_atTop 2] with Y lower hy
  intro C A ne covered
  have pr (q : ℕ) (h : q∈sievePrimes A Y) : q.Prime ∧ C.card<q := by
    obtain ⟨hq,nd⟩ := mem_filter.mp h
    have pp := (Nat.mem_primesLE.mp hq).2
    exact ⟨pp,lt_of_not_ge (fun lo => nd (covered q pp lo))⟩
  have lp : 0<log (Y:ℝ) := log_pos (by exact_mod_cast (by omega : 1<Y))
  exact (pow_le_pow_left₀ (by positivity) (lower A) _).trans (allowed_totient C _ ne pr)

#print axioms allowed_totient
#print axioms rough_allowed_lower
end
end Arxiv.«2211.10788».JointPrimeGcd
