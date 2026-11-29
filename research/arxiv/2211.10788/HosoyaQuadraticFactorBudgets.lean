import HosoyaQuadraticRootContent
import HosoyaQuadraticUnitRoots
import HosoyaAlmostPrimeParameters

/-! The total number of prime factors forced in a split quadratic fibre. -/
namespace Arxiv.«2211.10788».QuadraticIndex
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- A nonzero common divisor consumes its prime factors before the unbounded parameter varies. -/
private theorem budget_of_dvd {k g n : ℕ} (weight : Nat.IsAlmostPrime k n)
    (big : g<n) (dv : g∣n) : Ω g<k := by
  obtain ⟨h,rfl⟩ := dv
  have nz := weight.1
  have gp := left_ne_zero_of_mul nz
  have hp := right_ne_zero_of_mul nz
  have hh : 1<h := by
    by_contra! sm
    have : h=1 := by omega
    simp_all
  have fac := weight.2
  rw [cardFactors_mul gp hp] at fac
  have := cardFactors_pos_iff_one_lt.mpr hh
  omega

private theorem arbitrarily_large_scaled_class {g k T : ℕ} (gp : 0<g) (budget : Ω g<k)
    (tp : 0<T) {a : ℤ} (unit : IsCoprime a (T:ℤ)) (B : ℕ) :
    ∃ n : ℕ, B<n ∧ Nat.IsAlmostPrime k n ∧ (n:ℤ) ≡ g*a [ZMOD T] := by
  let h := k-Ω g-1
  have gap : Ω g+h+1=k := by dsimp [h]; omega
  obtain ⟨p,_,pp,one⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (q:=T) (a:=1) tp.ne' ⟨1,0,by ring⟩
  obtain ⟨q,big,qp,cls⟩ := Nat.forall_exists_prime_gt_and_zmodEq B tp.ne' unit
  let n := g*p^h*q
  have le : q≤n := Nat.le_mul_of_pos_left q (Nat.mul_pos gp (pow_pos pp.pos _))
  have nz : n≠0 := (Nat.mul_pos (Nat.mul_pos gp (pow_pos pp.pos _)) qp.pos).ne'
  refine ⟨n,big.trans_le le,⟨nz,?_⟩,?_⟩
  · simp only [n,cardFactors_mul (Nat.mul_ne_zero gp.ne' (pow_ne_zero _ pp.ne_zero)) qp.ne_zero,
      cardFactors_mul gp.ne' (pow_ne_zero _ pp.ne_zero),cardFactors_apply_prime_pow pp,
      cardFactors_apply_prime qp,gap]
  · simpa only [n,Nat.cast_mul,Nat.cast_pow,one_pow,mul_one] using
      ((one.pow h).mul_left (g:ℤ)).mul cls

/-- The precise common-factor budget for arbitrarily large k-almost primes
to be local roots of a split quadratic at every modulus. -/
theorem local_split_budget_iff (k : ℕ) (u v : ℤ) :
    (∀ T : ℕ, 0<T → ∀ B : ℕ, ∃ n : ℕ, B<n ∧ Nat.IsAlmostPrime k n ∧
      (T:ℤ) ∣ ((n:ℤ)-u)*(n-v)) ↔
    0<Int.gcd u v ∧ Ω (Int.gcd u v)<k := by
  constructor
  · intro all
    have required (g : ℕ) (gp : 0<g) (du : (g:ℤ)∣u) (dv : (g:ℤ)∣v) : Ω g<k := by
      obtain ⟨n,big,hn,hit⟩ := all (g^2) (pow_pos gp _) g
      have gd := common_dvd_of_product (by exact_mod_cast gp.ne') du dv (by exact_mod_cast hit)
      exact budget_of_dvd hn big (by exact_mod_cast gd)
    have gp : 0<Int.gcd u v := by
      by_contra! bad
      have zero : Int.gcd u v=0 := by omega
      have zu : u=0 := by simpa [zero] using Int.gcd_dvd_left u v
      have zv : v=0 := by simpa [zero] using Int.gcd_dvd_right u v
      have no := required (2^(k+1)) (by positivity) (by simp [zu]) (by simp [zv])
      rw [cardFactors_apply_prime_pow Nat.prime_two] at no
      omega
    exact ⟨gp,required _ gp (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..)⟩
  · rintro ⟨gp,budget⟩ T tp B
    let g := Int.gcd u v
    obtain ⟨u',v',cop,hu,hv⟩ := Int.exists_gcd_one gp
    obtain ⟨a,unit,dv⟩ := unit_root (Int.isCoprime_iff_gcd_eq_one.mpr cop) T tp
    obtain ⟨n,big,hn,cl⟩ := arbitrarily_large_scaled_class gp budget tp unit B
    have trans := (cl.sub_right u).mul (cl.sub_right v)
    have scaled : (T:ℤ) ∣ ((g:ℤ)*a-u)*(g*a-v) := by
      obtain ⟨j,hj⟩ := dv
      refine ⟨(g:ℤ)^2*j,?_⟩
      change u=u'*(g:ℤ) at hu
      change v=v'*(g:ℤ) at hv
      rw [hu,hv]
      linear_combination (g:ℤ)^2*hj
    exact ⟨n,big,hn,Int.modEq_zero_iff_dvd.mp (trans.trans (Int.modEq_zero_iff_dvd.mpr scaled))⟩

#print axioms local_split_budget_iff
end Arxiv.«2211.10788».QuadraticIndex
