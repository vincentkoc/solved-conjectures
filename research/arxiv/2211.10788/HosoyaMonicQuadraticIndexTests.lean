import HosoyaIndexMapLocalLimits
import HosoyaQuadraticFactorBudgets

/-! Congruence limits of the Hosoya sequence at monic quadratic functions
of prime or almost-prime parameters. -/
namespace Arxiv.«2211.10788».QuadraticIndex
open CongruenceClosure ProgressionClosure AlmostPrimeClosure
open scoped ArithmeticFunction.Omega

def quadratic (b c n : ℕ) : ℕ := n^2+b*n+c

private theorem factor_test {b c n T : ℕ} {w u v : ℤ}
    (hs : u+v= -(b:ℤ)) (hp : u*v=(c:ℤ)-w) :
    (quadratic b c n:ℤ) ≡ w [ZMOD T] ↔ (T:ℤ) ∣ ((n:ℤ)-u)*(n-v) := by
  rw [Int.modEq_comm,Int.modEq_iff_dvd]
  have eq : (quadratic b c n:ℤ)-w=((n:ℤ)-u)*(n-v) := by
    simp only [quadratic,Nat.cast_add,Nat.cast_pow,Nat.cast_mul]
    linear_combination (n:ℤ)*hs - hp
  rw [eq]

/-- A signed value in the closure of a monic quadratic at k-almost primes
has two integral preimages whose gcd costs strictly fewer than k prime factors. -/
theorem quadratic_local_limit_iff (b c k : ℕ) (w : ℤ) :
    LocalLimit (quadratic b c) (Nat.IsAlmostPrime k) w ↔
      ∃ u v : ℤ, u+v= -(b:ℤ) ∧ u*v=(c:ℤ)-w ∧
        0<Int.gcd u v ∧ Ω (Int.gcd u v)<k := by
  constructor
  · intro hits
    obtain ⟨u,v,hs,hp⟩ := splits_of_local_roots (b:ℤ) (c:ℤ) w (by
      intro T tp
      obtain ⟨n,_,_,cl⟩ := hits T tp 0
      exact ⟨n,by simpa only [quadratic,Nat.cast_add,Nat.cast_pow,Nat.cast_mul] using cl⟩)
    refine ⟨u,v,hs,hp,(local_split_budget_iff k u v).mp ?_⟩
    intro T tp B
    obtain ⟨n,big,hn,cl⟩ := hits T tp B
    exact ⟨n,big,hn,(factor_test hs hp).mp cl⟩
  · rintro ⟨u,v,hs,hp,gp,budget⟩ T tp B
    obtain ⟨n,big,hn,hit⟩ := (local_split_budget_iff k u v).mpr ⟨gp,budget⟩ T tp B
    exact ⟨n,big,hn,(factor_test hs hp).mpr hit⟩

/-- Classification for arbitrarily large parameters, with any finite set
of testing primes omitted and arbitrary offset and positive step. -/
theorem cofinal_quadratic_indices {r d E : ℕ} (hd : 0<d) (he : 0<E)
    (b c k : ℕ) (y : ℤ) :
    (∀ M : ℕ, 0<M → M.Coprime E → ∀ B : ℕ, ∃ n : ℕ, B<n ∧ Nat.IsAlmostPrime k n ∧
      Hit d r M y (quadratic b c n)) ↔
      ∃ u v : ℤ, u+v= -(b:ℤ) ∧ 0<Int.gcd u v ∧ Ω (Int.gcd u v)<k ∧
        signed (r+d*((c:ℤ)-u*v))=y := by
  have grows (n : ℕ) : n≤quadratic b c n :=
    (Nat.le_self_pow (by decide : 2≠0) n).trans (by dsimp [quadratic]; omega)
  rw [cofinal_index_map_iff _ grows _ hd he]
  constructor
  · rintro ⟨w,val,hl⟩
    obtain ⟨u,v,hs,hp,gp,budget⟩ := (quadratic_local_limit_iff b c k w).mp hl
    exact ⟨u,v,hs,gp,budget,by rwa [show (c:ℤ)-u*v=w by omega]⟩
  · rintro ⟨u,v,hs,gp,budget,val⟩
    exact ⟨_,val,(quadratic_local_limit_iff ..).mpr ⟨u,v,hs,by ring,gp,budget⟩⟩

/-- Without the lower bound on the parameter, actual values at a single
admissible input are the only additional possibility. -/
theorem modular_quadratic_indices {r d E : ℕ} (hd : 0<d) (he : 0<E)
    (b c k : ℕ) (y : ℤ) :
    (∀ M : ℕ, 0<M → M.Coprime E → ∃ n : ℕ, Nat.IsAlmostPrime k n ∧
      Hit d r M y (quadratic b c n)) ↔
      (∃ n : ℕ, Nat.IsAlmostPrime k n ∧ (lucasFibonacciSum (r+d*quadratic b c n):ℤ)=y) ∨
      ∃ u v : ℤ, u+v= -(b:ℤ) ∧ 0<Int.gcd u v ∧ Ω (Int.gcd u v)<k ∧
        signed (r+d*((c:ℤ)-u*v))=y := by
  have mono : Monotone (quadratic b c) := by intro i j h; dsimp [quadratic]; gcongr
  rw [restricted_modular_hits_iff _ mono _ he,cofinal_quadratic_indices hd he]

#print axioms quadratic_local_limit_iff
#print axioms cofinal_quadratic_indices
#print axioms modular_quadratic_indices
end Arxiv.«2211.10788».QuadraticIndex
