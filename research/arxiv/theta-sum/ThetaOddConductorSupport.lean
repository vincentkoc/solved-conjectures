import ThetaExactPrimitivePopulation

/-! Every odd modulus greater than one supports a primitive odd character. -/
namespace Arxiv.«2501.03234».ThetaOddConductorSupport
open Finset ArithmeticFunction ThetaPrimitiveConductorCount ThetaPrimitiveMomentLower
open scoped ArithmeticFunction.Moebius
noncomputable section

private theorem local_count {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (k : ℕ) :
    1 ≤ prim (p^(k+1)) ∧ (prim (p^(k+1)) ≤ 1 → p=3 ∧ k=0) := by
  rw [prime_power hp,Nat.totient_prime_pow_succ hp]
  have h : (3:ℝ) ≤ p := by exact_mod_cast h3
  cases k with
  | zero =>
    simp only [pow_zero,one_mul,Nat.totient_one,Nat.cast_one,Nat.cast_sub hp.one_le]
    constructor
    · linarith
    · intro hab
      refine ⟨?_,trivial⟩
      exact_mod_cast (show (p:ℝ)=3 by linarith)
  | succ k =>
    rw [Nat.totient_prime_pow_succ hp]
    push_cast [Nat.cast_sub hp.one_le]
    have hpk : (1:ℝ) ≤ (p:ℝ)^k := one_le_pow₀ (by linarith)
    have hs : (4:ℝ) ≤ ((p:ℝ)-1)^2 := by nlinarith only [h,sq_nonneg ((p:ℝ)-3)]
    have H := mul_le_mul hpk hs (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ (p:ℝ)^k)
    rw [pow_succ]
    exact ⟨by nlinarith only [H],by intro he;exfalso;nlinarith only [H,he]⟩

theorem primitive_population {q : ℕ} (ho : Odd q) (hq : 3<q) : 1 < prim q := by
  let s := q.primeFactors
  let f := fun p : ℕ => p^(q.factorization p)
  have hp (p : ℕ) (hm : p∈s) : 1 ≤ prim (f p) ∧ (prim (f p) ≤ 1 → p=3 ∧ f p=3) := by
    have pr := Nat.prime_of_mem_primeFactors hm
    have hn : p≠2 := by rintro rfl;exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
    have hs : p∈q.factorization.support := by rwa [Nat.support_factorization]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hs)
    have H := local_count pr (by have := pr.two_le;omega) k
    dsimp only [f];rw [hk]
    refine ⟨H.1,fun he => ?_⟩
    obtain ⟨rfl,rfl⟩ := H.2 he
    norm_num
  have eq : ∏ p∈s,prim (f p)=prim q := (prim_mult.multiplicative_factorization prim ho.pos.ne').symm
  by_contra! h
  have each (p : ℕ) (hm : p∈s) : p=3 ∧ f p=3 := by
    apply (hp p hm).2
    have hrest : 1 ≤ ∏ j∈s.erase p,prim (f j) := one_le_prod (fun j hj => (hp j (mem_of_mem_erase hj)).1)
    rw [←eq,←mul_prod_erase s _ hm] at h
    exact (le_mul_of_one_le_right (zero_le_one.trans (hp p hm).1) hrest).trans h
  obtain ⟨p,hp'⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1<q)
  obtain ⟨rfl,h₃⟩ := each p hp'
  have E : (∏ p∈s,f p)=f 3 := prod_eq_single_of_mem 3 hp' (fun p hp hn => (hn (each p hp).1).elim)
  rw [show (∏ p∈s,f p)=q from (Nat.prod_primeFactors_pow_factorization ho.pos.ne').symm,h₃] at E
  omega

theorem nonempty {q : ℕ} [NeZero q] (ho : Odd q) (hq : 1<q) : (good q).Nonempty := by
  have h := ThetaPrimitiveOddCount.exact_count ho
  have hμ : ((μ q:ℤ):ℝ) ≤ 1 := by exact_mod_cast (le_abs_self _).trans (abs_moebius_le_one (n:=q))
  apply card_pos.mp
  by_contra! he
  rw [show (good q).card=0 by omega,Nat.cast_zero,mul_zero] at h
  by_cases h3 : q=3
  · subst q
    have hp : Nat.Prime 3 := by decide
    rw [moebius_apply_prime hp] at h
    have H := (local_count hp (le_refl _) 0).1
    norm_num at H h
    linarith
  · have hgt : 3<q := by obtain ⟨k,hk⟩ := ho;omega
    linarith only [primitive_population ho hgt,h,hμ]

#print axioms primitive_population
#print axioms nonempty
end
end Arxiv.«2501.03234».ThetaOddConductorSupport
