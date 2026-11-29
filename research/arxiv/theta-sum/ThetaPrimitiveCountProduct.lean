import ThetaPrimitiveConductorCount

/-! A uniform lower bound for the primitive character count at every odd modulus. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveCountProduct
open Finset Real ArithmeticFunction ThetaPrimitiveConductorCount
noncomputable section

private theorem telescope (n : ℕ) :
    ∏ d∈Icc 3 (n+2),factor d=((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num [factor]
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,prod_Icc_succ_top (by omega),ih]
    unfold factor
    push_cast
    have hn : 0≤(n:ℝ) := by positivity
    have e : (n:ℝ)+2+1-1=(n:ℝ)+2 := by ring
    rw [e]
    field_simp <;> ring

theorem product_lower {q : ℕ} (hodd : Odd q) : (1:ℝ)/2≤∏ p∈q.primeFactors,factor p := by
  have hsub : q.primeFactors⊆Icc 3 (q+2) := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have hn : p≠2 := by rintro rfl;exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact mem_Icc.mpr ⟨by have := pr.two_le;omega,(Nat.le_of_mem_primeFactors hp).trans (by omega)⟩
  apply le_trans _ (prod_le_prod_of_subset_of_le_one hsub (fun p hp => (factor_bounds (mem_Icc.mp hp).1).1)
    (fun p hp _ => (factor_bounds (mem_Icc.mp hp).1).2))
  rw [telescope]
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem all_odd {q : ℕ} (hodd : Odd q) : (q.totient:ℝ)^2/2≤(q:ℝ)*prim q := by
  let e := q.factorization
  let f := fun p : ℕ => p^(e p)
  have hq := hodd.pos.ne'
  have h₁ : ∏ p∈q.primeFactors,(f p:ℝ)=(q:ℝ) := by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hq).symm
  have h₂ : ∏ p∈q.primeFactors,((f p).totient:ℝ)=(q.totient:ℝ) :=
    (phi_mult.multiplicative_factorization phi hq).symm
  have h₃ : ∏ p∈q.primeFactors,prim (f p)=prim q := (prim_mult.multiplicative_factorization prim hq).symm
  have hloc (p : ℕ) (hp : p∈q.primeFactors) : factor p*((f p).totient:ℝ)^2≤(f p:ℝ)*prim (f p) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have hn : p≠2 := by rintro rfl;exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hmem : p∈q.factorization.support := by rwa [Nat.support_factorization]
    have he : 0<e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    dsimp [f];rw [hk,Nat.cast_pow]
    exact local_lower pr (by have := pr.two_le;omega) k
  have hnn (p : ℕ) (hp : p∈q.primeFactors) : 0≤factor p*((f p).totient:ℝ)^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    have pr := Nat.prime_of_mem_primeFactors hp
    have hn : p≠2 := by rintro rfl;exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact (factor_bounds (by have := pr.two_le;omega : 3≤p)).1
  have hb := prod_le_prod hnn hloc
  rw [prod_mul_distrib,prod_pow,h₂,prod_mul_distrib,h₁,h₃] at hb
  nlinarith only [hb,mul_le_mul_of_nonneg_right (product_lower hodd) (sq_nonneg (q.totient:ℝ))]

#print axioms product_lower
#print axioms all_odd
end
end Arxiv.«2501.03234».ThetaPrimitiveCountProduct
