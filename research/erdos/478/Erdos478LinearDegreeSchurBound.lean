import Erdos478PolynomialValueExclusions
import Erdos478BoundedSchurPrime

/-! A monic polynomial has a value with a prime factor outside any finite
prime set. The excluded set enters through its cardinality. The final value
bound raises a polynomial in the window size and root bound to the degree. -/
namespace Erdos478.TrimmedSchur
open Finset Polynomial
open scoped Polynomial

def nodes (d b : ℕ) := 2*(b*d+1)

theorem factorial_ceiling (N : ℕ) : N.factorial≤(N+1)^N := by
  rw [←prod_range_add_one_eq_factorial]
  calc
    _ ≤ ∏ _i∈range N,(N+1) := prod_le_prod' fun i hi ↦ by have := mem_range.mp hi;omega
    _ = _ := by simp

theorem outside_factor (Q : Finset ℕ) (primes : ∀ q∈Q,q.Prime) (d M : ℕ) (hd : 0 < d)
    (g : ℤ[X]) (mon : g.Monic) (deg : g.natDegree=d)
    (large : ∀ i∈range (nodes d Q.card),(nodes d Q.card+1)^(5*d)≤(value g M i).natAbs) :
    ∃ i∈range (nodes d Q.card),∃ q∈(value g M i).natAbs.primeFactors,q∉Q := by
  classical
  let N := nodes d Q.card
  have np : 0 < N := by dsimp [N,nodes];omega
  have nz (i : ℕ) (hi : i∈range N) : value g M i≠0 := by
    intro e
    have h := large i hi
    rw [e,Int.natAbs_zero] at h
    exact (Nat.not_lt_of_ge h) (pow_pos (Nat.succ_pos _) _)
  by_contra! smooth
  obtain ⟨R,sub,cr,bound⟩ := trim_set Q primes M N d g mon deg
  have dv := smooth_product Q R d N (value g M) (fun i hi ↦ nz i (sub hi)) (fun i hi ↦ smooth i (sub hi)) bound
  have lower : ((N+1)^(5*d))^R.card≤∏ i∈R,(value g M i).natAbs := by
    simpa only [prod_const] using (prod_le_prod' (s:=R) fun i hi ↦ large i (sub hi))
  have upper := (Nat.le_of_dvd (pow_pos N.factorial_pos _) dv).trans (Nat.pow_le_pow_left (factorial_ceiling N) (2*d))
  have bad := lower.trans upper
  rw [←pow_mul,←pow_mul] at bad
  have half : 2*N < 5*R.card := by dsimp [N,nodes] at cr ⊢;omega
  have wrong : N*(2*d) < (5*d)*R.card := by
    calc
      _ = d*(2*N) := by ring
      _ < d*(5*R.card) := Nat.mul_lt_mul_of_pos_left half hd
      _ = _ := by ring
  exact (not_lt_of_ge bad) (Nat.pow_lt_pow_right (by omega : 1 < N+1) wrong)

theorem eval_size {I : Type*} [Fintype I] (g : ℤ[X]) (a : I → ℂ)
    (roots : g.map (Int.castRingHom ℂ)=∏ i,(X-C (a i))) (x U L : ℕ)
    (ha : ∀ i,‖a i‖≤U) (hx : L+U≤x) :
    L^(Fintype.card I)≤(g.eval (x:ℤ)).natAbs ∧ (g.eval (x:ℤ)).natAbs≤(x+U)^(Fintype.card I) := by
  classical
  have e := congrArg (eval (x:ℂ)) roots
  have hv : (g.map (Int.castRingHom ℂ)).eval (x:ℂ)=(((g.eval (x:ℤ)):ℤ):ℂ) := by simp
  rw [hv,eval_prod] at e
  simp only [eval_sub,eval_X,eval_C] at e
  have id : ((g.eval (x:ℤ)).natAbs:ℝ)=∏ i,‖(x:ℂ)-a i‖ := by
    simpa only [Nat.cast_natAbs,Int.cast_abs,Complex.norm_intCast,norm_prod] using congrArg (fun z : ℂ ↦ ‖z‖) e
  have lo (i : I) : (L:ℝ)≤‖(x:ℂ)-a i‖ := by
    have le := norm_sub_norm_le (x:ℂ) (a i)
    have lim := ha i
    have h : (L:ℝ)+U≤x := by exact_mod_cast hx
    simp only [Complex.norm_natCast] at le
    linarith
  have up (i : I) : ‖(x:ℂ)-a i‖≤(x:ℝ)+U := (norm_sub_le ..).trans (by simpa using add_le_add_left (ha i) (x:ℝ))
  have hl := prod_le_prod (s:=univ) (fun _ _ ↦ Nat.cast_nonneg L) (fun i _ ↦ lo i)
  have hh := prod_le_prod (s:=univ) (fun i _ ↦ norm_nonneg ((x:ℂ)-a i)) (fun i _ ↦ up i)
  simp only [prod_const,card_univ,←id] at hl hh
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.nodes
#print axioms Erdos478.TrimmedSchur.factorial_ceiling
#print axioms Erdos478.TrimmedSchur.outside_factor
#print axioms Erdos478.TrimmedSchur.eval_size
