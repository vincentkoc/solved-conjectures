import HosoyaPolynomialAbsenceLimits
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Rootless monic polynomials through degree four miss at least a quarter
of primes in the prime-average normalization. Repeated factors are allowed. -/
namespace Arxiv.«2211.10788».RootObstruction
open Polynomial Erdos478 Erdos478.RootMoments Erdos478.FrobeniusCounts Erdos478.CollisionLaw Filter
open scoped Classical Topology
noncomputable section

private theorem two_le_rootless {f : ℤ[X]} (hm : f.Monic) (pos : 0<f.natDegree)
    (noRoot : ∀ x : ℤ, f.eval x≠0) : 2≤f.natDegree := by
  by_contra! lo
  have eq := hm.eq_X_add_C (show f.natDegree=1 by omega)
  apply noRoot (-(f.coeff 0))
  conv_lhs => arg 2; rw [eq]
  simp

private theorem quadratic_irreducible {f : ℤ[X]} (hm : f.Monic) (deg : f.natDegree=2)
    (hr : ∀ x : ℤ, f.eval x≠0) : Irreducible (f.map (Int.castRingHom ℚ)) := by
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  exact Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => hr x (isRoot_of_mem_roots hx)

theorem rootless_quartic_absence_limit (A : PrimeAverage) {f : ℤ[X]}
    (hm : f.Monic) (pos : 0<f.natDegree) (deg : f.natDegree≤4)
    (noRoot : ∀ x : ℤ, f.eval x≠0) :
    ∃ δ : ℝ, 1≤4*δ ∧ Tendsto (fun X => A.avg X (absence f)) atTop (𝓝 δ) := by
  have lo := two_le_rootless hm pos noRoot
  by_cases irr : Irreducible f
  · have ir := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp irr
    obtain ⟨δ,bound,lim⟩ := irreducible_absence_limit A hm ir lo
    have dp : 0≤δ := by
      by_contra! neg
      linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg f.natDegree) neg.le]
    exact ⟨δ,bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast deg) dp),lim⟩
  have ne : f≠1 := by rintro rfl; simp at pos
  rw [hm.irreducible_iff_natDegree,and_iff_right ne] at irr
  push Not at irr
  obtain ⟨u,v,um,vm,fac,hup,hvp⟩ := irr
  have ru (x : ℤ) : u.eval x≠0 := by
    intro h
    exact noRoot x (by rw [←fac,eval_mul,h,zero_mul])
  have rv (x : ℤ) : v.eval x≠0 := by
    intro h
    exact noRoot x (by rw [←fac,eval_mul,h,mul_zero])
  have ul := two_le_rootless um (by omega) ru
  have vl := two_le_rootless vm (by omega) rv
  have sum : u.natDegree+v.natDegree=f.natDegree := by rw [←fac,natDegree_mul um.ne_zero vm.ne_zero]
  have ud : u.natDegree=2 := by omega
  have vd : v.natDegree=2 := by omega
  exact fac ▸ quadratic_pair_absence_limit A um vm (quadratic_irreducible um ud ru)
    (quadratic_irreducible vm vd rv) ud vd

theorem obstruction_prime_above {f : ℤ[X]} (hm : f.Monic) (pos : 0<f.natDegree)
    (deg : f.natDegree≤4) (noRoot : ∀ x : ℤ, f.eval x≠0) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ ∀ x : ZMod p, f.eval₂ (Int.castRingHom _) x≠0 := by
  by_contra! fail
  obtain ⟨δ,bound,lim⟩ := rootless_quartic_absence_limit mertensAverage hm pos deg noRoot
  have zero : Tendsto (fun X => mertensAverage.avg X (absence f)) atTop (𝓝 0) := by
    apply mean_of_change mertensAverage (b:=0) B
    · intro p big pp
      have nr : primeRoots f p≠0 := by
        intro eq
        obtain ⟨x,hx⟩ := fail p big pp
        exact (primeRoots_zero pp f).mp eq x hx
      simp [absence,nr]
    · simp
  have eq := tendsto_nhds_unique lim zero
  linarith

#print axioms rootless_quartic_absence_limit
#print axioms obstruction_prime_above
end
end Arxiv.«2211.10788».RootObstruction
