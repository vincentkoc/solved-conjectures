import HosoyaIndexFrobeniusCensus
import HosoyaDistinctFactorDegreeCounts

/-! A calculation in the two-dimensional base algebra gives each divisor-sum of factor counts. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial QuadraticAlgebra
open scoped Polynomial Classical
noncomputable section

def indexWeight (p r : ℕ) : QuadraticAlgebra (ZMod p) 1 1 := (3+omega)*omega^r

private theorem scalar_test {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    {a b : K} (ha : a^2=a+1) (hb : b^2=b+1) (ab : a≠b) {r : ℕ} (au : (3+a)*a^r≠0) (k : ℕ) :
    (((3+b)*b^r)/((3+a)*a^r))^k=1 ↔ ((indexWeight p r)^k).im=0 := by
  let i := algebraMap (ZMod p) K
  let z := (indexWeight p r)^k
  have ev {t : K} (ht : t^2=t+1) : ((3+t)*t^r)^k=i z.re+i z.im*t := by
    let f : QuadraticAlgebra (ZMod p) 1 1 →ₐ[ZMod p] K :=
      QuadraticAlgebra.lift ⟨t,by simpa [pow_two,add_comm] using ht⟩
    have w : f omega=t := by change (0:ZMod p) • (1:K)+(1:ZMod p) • t=t; simp
    have fv : f z=i z.re+i z.im*t := by change z.re • (1:K)+z.im • t=_;simp [Algebra.smul_def,i]
    simpa only [z,indexWeight,map_pow,map_mul,map_add,map_ofNat,w] using fv
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ au),ev hb,ev ha,add_right_inj,mul_eq_mul_left_iff]
  simp [ab.symm,i,z]

def predictedRoots (p r d n : ℕ) : ℕ :=
  let M := extensionTorusOrder p n
  let g := M.gcd d
  let u := indexWeight p r
  (if (u^(M/g)).im=0 then g else 0)-(if u.im=0 then 1 else 0)

theorem upper_degree_count_sum {p : ℕ} [Fact p.Prime] (hp5 : p≠5) (hp11 : p≠11)
    (r : ℕ) {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    (∑ k ∈ n.divisors, k*degreeCount ((upperIndexPolynomial r d).map (Int.castRingHom (ZMod p))) k)
      = predictedRoots p r d n := by
  let K := AlgebraicClosure (ZMod p)
  let F := (upperIndexPolynomial r d).map (Int.castRingHom (ZMod p))
  have h5 := (CharP.cast_eq_zero_iff K p 5).not.mpr (fun dv => hp5 ((Nat.dvd_prime (by decide)).mp dv |>.resolve_left (Fact.out : p.Prime).ne_one))
  have h11 := (CharP.cast_eq_zero_iff K p 11).not.mpr (fun dv => hp11 ((Nat.dvd_prime (by decide)).mp dv |>.resolve_left (Fact.out : p.Prime).ne_one))
  obtain ⟨a,b,ha,hb,hba,ab,au,bu⟩ := upperIndexForm_conjugate_data K h5 h11 r
  have nz : F≠0 := by
    intro hf
    have ev : F.aeval (-b)=0 := by rw [hf,map_zero]
    rw [upperIndexPolynomial_aeval] at ev
    exact ((upperIndexForm_affine_fiber ha hb ab au hd).mp ev).1 (neg_add_cancel _)
  change (∑ k ∈ n.divisors, k*degreeCount F k)=_
  rw [←extension_count_divisor_sum nz hn.ne']
  change extensionRootCount p r d n=_
  rw [extension_root_count_at_pair hp5 ha hb hba ab au bu hd hn]
  simp only [predictedRoots,scalar_test (p:=p) ha hb ab au (extensionTorusOrder p n / (extensionTorusOrder p n).gcd d),
    show (((3+b)*b^r)/((3+a)*a^r))=1 ↔ (indexWeight p r).im=0 by simpa using scalar_test ha hb ab au 1]

theorem upper_exact_degree_count {p : ℕ} [Fact p.Prime] (hp5 : p≠5) (hp11 : p≠11)
    (r : ℕ) {d n : ℕ} (hd : 0<d) (hn : 0<n) :
    let F := (upperIndexPolynomial r d).map (Int.castRingHom (ZMod p))
    degreeCount F n=(predictedRoots p r d n-∑ k ∈ n.properDivisors, k*degreeCount F k)/n := by
  have h := upper_degree_count_sum hp5 hp11 r hd hn
  rw [←Nat.insert_self_properDivisors hn.ne',Finset.sum_insert Nat.self_notMem_properDivisors] at h
  simp only
  rw [←h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hn]

#print axioms upper_degree_count_sum
#print axioms upper_exact_degree_count
end
end Arxiv.«2211.10788».IndexFactorCensus
