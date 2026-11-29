import HosoyaBudgetedResidues

/-! A cofinal modular root at a parameter with exactly k prime factors
is equivalent to a prime-intersective scaling with a strictly smaller fixed cost. -/
namespace Arxiv.«2211.10788».FactorBudget
open Polynomial ArithmeticFunction PrimeFibre Finset
open scoped ArithmeticFunction.Omega Classical

def cofinalRoots (f : ℤ[X]) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0<m → ∀ B : ℕ, ∃ n : ℕ, B<n ∧ Nat.IsAlmostPrime k n ∧ (m:ℤ) ∣ f.eval (n:ℤ)

theorem roots_of_scaling {f : ℤ[X]} {d k : ℕ} (dp : 0<d) (cost : Ω d<k)
    (roots : PrimeIntersective (scale f d)) : cofinalRoots f k := by
  intro m mp B
  obtain ⟨a,au,root⟩ := roots m mp
  obtain ⟨p,_,pr,neutral⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (q:=m) (a:=1) mp.ne' ⟨1,0,by ring⟩
  obtain ⟨q,big,qr,cl⟩ := Nat.forall_exists_prime_gt_and_zmodEq B mp.ne' au
  let e := k-Ω d-1
  have eq : Ω d+e+1=k := by dsimp [e];omega
  let t := d*p^e*q
  have dpow := Nat.mul_pos dp (pow_pos pr.pos e)
  refine ⟨t,big.trans_le (Nat.le_mul_of_pos_left _ dpow),⟨(Nat.mul_pos dpow qr.pos).ne',?_⟩,?_⟩
  · simp only [t,cardFactors_mul dpow.ne' qr.ne_zero,cardFactors_mul dp.ne' (pow_ne_zero _ pr.ne_zero),
      cardFactors_apply_prime_pow pr,cardFactors_apply_prime qr,eq]
  · have congr := ((neutral.pow e).mul_left (d:ℤ)).mul cl
    have hit : (t:ℤ) ≡ (d:ℤ)*a [ZMOD m] := by
      simpa only [t,Nat.cast_mul,Nat.cast_pow,one_pow,mul_one] using congr
    exact Int.modEq_zero_iff_dvd.mp ((polynomial_congr f hit).trans
      (Int.modEq_zero_iff_dvd.mpr ((eval_scale f d a) ▸ root)))

theorem finite_divisor_budget {g : ℤ[X]} (nz : g.eval 0 ≠ 0) (k : ℕ) :
    cofinalRoots g k ↔ ∃ d∈(g.eval 0).natAbs.divisors, Ω d<k ∧ PrimeIntersective (scale g d) := by
  constructor
  · intro roots
    classical
    by_contra! fail
    let t := (g.eval 0).natAbs
    let S := t.divisors.filter fun d => Ω d<k
    have obstruct (d : S) : ∃ m : ℕ, 0<m ∧ ¬UnitRoot (scale g d) m := by
      by_contra! all
      have mem := mem_filter.mp d.prop
      exact fail d.val mem.1 mem.2 all
    choose m pos missing using obstruct
    let M := ∏ j : S, m j
    have mp : 0<M := prod_pos (fun j _ => pos j)
    obtain ⟨n,big,budget,hit⟩ := roots (M*t) (Nat.mul_pos mp (Int.natAbs_pos.mpr nz)) t
    obtain ⟨d,div,ok,a,au,hit⟩ := split_parameter g nz big budget hit
    let j : S := ⟨d,mem_filter.mpr ⟨div,ok⟩⟩
    have dv : (m j:ℤ) ∣ M := by exact_mod_cast (dvd_prod_of_mem m (mem_univ j) : m j ∣ M)
    exact missing j ⟨a,au.of_isCoprime_of_dvd_right dv,dv.trans hit⟩
  · rintro ⟨d,inset,cost,all⟩
    exact roots_of_scaling (Nat.pos_of_mem_divisors inset) cost all

#print axioms roots_of_scaling
#print axioms finite_divisor_budget
end Arxiv.«2211.10788».FactorBudget
