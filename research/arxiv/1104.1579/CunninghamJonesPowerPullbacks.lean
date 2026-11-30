import CunninghamJonesToricZeroFibre

/-! The exponential parameter admits every power pullback in the absolute irreducibility test. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem binomial_irreducible_at_simple_root (q : K[X]) {a : K} (root : q.eval a=0)
    (reg : q.derivative.eval a≠0) {d : ℕ} (hd : 0<d) :
    Irreducible ((X : K[X][X])^d+C q) := by
  let P : Ideal K[X] := Ideal.span {X-C a}
  let f := (X : K[X][X])^d+C q
  have prime : P.IsPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero a)).mpr (prime_X_sub_C a)
  have deg : f.natDegree=d := by simp [f,natDegree_add_C]
  have mon : f.Monic := (monic_X_pow d).add_of_left (degree_C_le.trans_lt
    (natDegree_pos_iff_degree_pos.mp (by simpa using hd)))
  have qn : q≠0 := fun h => reg (by simp [h])
  apply IsEisensteinAt.irreducible (𝓟:=P) (f:=f) _ prime mon.isPrimitive (deg ▸ hd)
  apply mon.isEisensteinAt_of_mem_of_notMem prime.ne_top
  · intro i hi
    have ne : d≠i := by omega
    by_cases iz : i=0
    · subst i
      simpa [f,coeff_X_pow,Ne.symm hd.ne',P,Ideal.mem_span_singleton,dvd_iff_isRoot,IsRoot] using root
    · simp [f,coeff_X_pow,ne.symm,coeff_C,iz]
  · have hq : q∉P^2 := by
      rw [show P=Ideal.span {X-C a} from rfl,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      intro h
      have m : 1 < q.rootMultiplicity a := (le_rootMultiplicity_iff qn).mpr h
      exact reg ((one_lt_rootMultiplicity_iff_isRoot qn).mp m).2
    simpa [f,coeff_X_pow,hd.ne',Ne.symm hd.ne'] using hq

def exponentialModel (K : Type*) [Field K] (n : ℕ) : K[X] :=
  C (3/2 : K)*zeroFibre K n

def powerPullback (K : Type*) [Field K] (n d : ℕ) : K[X][X] :=
  Bivariate.swap ((X : K[X][X])^d+C (exponentialModel K n))

theorem pullback_irreducible [IsAlgClosed K] [CharZero K] {n d : ℕ} (hn : 0<n) (hd : 0<d) :
    Irreducible (powerPullback K n d) := by
  have deg : (zeroFibre K n).natDegree=n := natDegree_sub_C.trans (geom_shape n).2
  obtain ⟨a,r⟩ := IsAlgClosed.exists_root (zeroFibre K n)
    (fun h => by have := natDegree_eq_zero_iff_degree_le_zero.mpr h.le; omega)
  have val : (geom K n).eval a=(3:K)⁻¹ := sub_eq_zero.mp (by simpa [zeroFibre,IsRoot] using r)
  have crit := zero_parameter_regular hn (x:=a) (by rw [val];norm_num)
  unfold powerPullback
  apply (MulEquiv.irreducible_iff (f:=Bivariate.swap)).mpr
  apply binomial_irreducible_at_simple_root _ (a:=a) _ _ hd
  · simp [exponentialModel,show (zeroFibre K n).eval a=0 from r]
  · simpa [exponentialModel,zeroFibre,derivative_mul] using mul_ne_zero (by norm_num : (3/2:K)≠0) crit

#print axioms binomial_irreducible_at_simple_root
#print axioms pullback_irreducible
end
end CunninghamChain.JonesMonodromy
