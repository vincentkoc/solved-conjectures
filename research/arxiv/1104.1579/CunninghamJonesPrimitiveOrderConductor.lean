import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.Localization.Integral
import Mathlib

/-! The conductor of an integral primitive generator contains a nonzero rational integer. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Algebra NumberField
open scoped Polynomial NumberField nonZeroDivisors Classical
noncomputable section

theorem primitive_order_denominator {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (gen : pb.gen=(θ:K)) (x : 𝓞 K) :
    ∃ c : ℤ, c≠0 ∧ (c : 𝓞 K)*x∈Algebra.adjoin ℤ {θ} := by
  obtain ⟨V,hV⟩ := pb.exists_eq_aeval' (x:K)
  let W := IsLocalization.integerNormalization (nonZeroDivisors ℤ) V
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) V
  change W.map (algebraMap ℤ ℚ)=c • V at he
  have ie : aeval pb.gen W=(c:K)*(x:K) := by
    rw [←aeval_map_algebraMap (A:=ℚ),he,hV,map_zsmul,zsmul_eq_mul]
  refine ⟨c,mem_nonZeroDivisors_iff_ne_zero.mp hc,?_⟩
  have val : aeval θ W=(c:𝓞 K)*x := by
    apply Subtype.ext
    change algebraMap (𝓞 K) K (aeval θ W)=(c:K)*(x:K)
    rw [←aeval_algebraMap_apply]
    change aeval (θ:K) W=_
    rwa [←gen]
  rw [←val]
  exact aeval_mem_adjoin_singleton _ _

theorem primitive_conductor_contains_integer {K : Type*} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (θ : 𝓞 K) (gen : pb.gen=(θ:K)) :
    ∃ D : ℤ, D≠0 ∧ (D : 𝓞 K)∈conductor ℤ θ := by
  classical
  let B := NumberField.RingOfIntegers.basis K
  choose c nz contains using (fun i => primitive_order_denominator pb θ gen (B i))
  let D := ∏ i, c i
  have nonzero : D≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => nz i
  refine ⟨D,nonzero,mem_conductor_iff.mpr fun x => ?_⟩
  let A := Algebra.adjoin ℤ {θ}
  have inside (i) : (D:𝓞 K)*B i∈A := by
    obtain ⟨u,hu⟩ : c i∣D := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    rw [hu,Int.cast_mul,mul_right_comm,mul_comm _ (u:𝓞 K)]
    exact A.mul_mem (A.algebraMap_mem u) (contains i)
  rw [←B.sum_repr x,Finset.mul_sum]
  apply A.sum_mem
  intro i _
  rw [mul_smul_comm]
  exact A.smul_mem (inside i) _

#print axioms primitive_order_denominator
#print axioms primitive_conductor_contains_integer
end
end CunninghamChain.JonesFactorCounting
