import HosoyaPolynomialDivisorDensity

/-! Progression restrictions and the density of one-sided polynomial divisibility. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Polynomial Finset Filter Topology
open scoped Classical
noncomputable section

/-- Relative density one persists on every positive-step progression of parameters. -/
theorem missing_prime_density_on_progression (f : ℤ[X]) (hd : 0<f.natDegree)
    (r d k a t : ℕ) (dp : 0<d) (tp : 0<t) :
    Tendsto (fun Y : ℕ => (Nat.count (fun n => manyMissing f r d k (a+t*n)) Y:ℝ)/Y) atTop (𝓝 1) := by
  let q : ℤ[X] := C (t:ℤ)*X+C (a:ℤ)
  have qd : q.natDegree=1 := by apply natDegree_linear;exact_mod_cast tp.ne'
  have deg : 0<(f.comp q).natDegree := by rw [natDegree_comp,qd,mul_one];exact hd
  have h := missing_prime_density_one (f.comp q) deg (r+d*a) (d*t) k (Nat.mul_pos dp tp)
  have same (n : ℕ) : manyMissing (f.comp q) (r+d*a) (d*t) k n ↔ manyMissing f r d k (a+t*n) := by
    simp only [manyMissing,eval_comp,q,eval_add,eval_mul,eval_C,eval_X,Nat.cast_add,Nat.cast_mul]
    rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,add_comm ((t:ℤ)*n) (a:ℤ)]
  have eq : manyMissing (f.comp q) (r+d*a) (d*t) k=(fun n => manyMissing f r d k (a+t*n)) :=
    funext fun n => propext (same n)
  simpa only [eq] using h

/-- No condition on the complementary integer sequence is needed. -/
theorem polynomial_divisibility_density_zero (f : ℤ[X]) (hd : 0<f.natDegree) (r d : ℕ) (dp : 0<d) :
    Tendsto (fun X : ℕ => (Nat.count (fun n => f.eval (n:ℤ)∣(lucasFibonacciSum (r+d*n):ℤ)) X:ℝ)/X)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ (exceptional_density_zero f hd r d 1 dp)
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.count_eq_card_filter_range]
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨int,dvd⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨int,?_⟩
  rintro ⟨T,size,all⟩
  obtain ⟨p,pm⟩ := card_pos.mp size
  obtain ⟨_,pf,miss⟩ := all p pm
  exact miss (by exact_mod_cast pf.trans dvd)

/-- In particular an arbitrary integer cofactor cannot complete this factorization
on a positive-density set of parameters. -/
theorem polynomial_factorization_density_zero (f : ℤ[X]) (hd : 0<f.natDegree)
    (r d : ℕ) (dp : 0<d) (g : ℕ→ℤ) :
    Tendsto (fun X : ℕ => (Nat.count (fun n => f.eval (n:ℤ)*g n=(lucasFibonacciSum (r+d*n):ℤ)) X:ℝ)/X)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ (polynomial_divisibility_density_zero f hd r d dp)
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Nat.count_eq_card_filter_range]
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨mem,eq⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem,g n,eq.symm⟩

#print axioms missing_prime_density_on_progression
#print axioms polynomial_divisibility_density_zero
#print axioms polynomial_factorization_density_zero
end
end Arxiv.«2211.10788».PolynomialEscape
