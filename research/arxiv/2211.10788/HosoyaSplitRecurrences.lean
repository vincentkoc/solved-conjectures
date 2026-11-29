import HosoyaNewtonComponents
import Mathlib.Algebra.LinearRecurrence

/-! Finite exponential-polynomial tails for arbitrary-order split linear recurrences. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset Filter
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def EventuallySpectral (f : ℕ → K) : Prop :=
  ∃ F : FrequencyAlgebra K, ∀ᶠ n in atTop, f n=momentHom n F

omit [CharZero K] in
theorem shift_power (f : ℕ → K) (k n : ℕ) :
    ((sequenceShift^k : Module.End K (ℕ → K)) f) n=f (n+k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    change ((sequenceShift^k : Module.End K (ℕ→K)) f) (n+1)=_
    rw [ih]
    congr 1
    omega

private theorem component_tail {a : K} {k : ℕ} {f : ℕ→K}
    (h : f ∈ LinearMap.ker (aeval sequenceShift ((X-C a)^k))) :
    EventuallySpectral f := by
  have z := LinearMap.mem_ker.mp h
  simp only [map_pow,map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at z
  by_cases ha : a=0
  · subst a
    simp only [zero_smul,sub_zero] at z
    refine ⟨0,(eventually_ge_atTop k).mono ?_⟩
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [shift_power,add_comm] using congrFun z j
  · obtain ⟨p,hp⟩ := generalized_frequency ha z
    exact ⟨MonoidAlgebra.single a p,Eventually.of_forall fun n => by
      rw [hp]; simp [momentHom,mul_comm]⟩

private theorem product_tail (s : Finset K) (k : K→ℕ) {f : ℕ→K}
    (h : f∈LinearMap.ker (aeval sequenceShift (∏ a ∈ s, (X-C a)^(k a)))) :
    EventuallySpectral f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have zero : f=0 := by simpa using LinearMap.mem_ker.mp h
    exact ⟨0,by simp [zero]⟩
  | @insert a s fresh ih =>
    have cop : IsCoprime ((X-C a)^(k a)) (∏ b ∈ s, (X-C b)^(k b)) := by
      apply IsCoprime.prod_right
      intro b hb
      apply IsCoprime.pow
      apply isCoprime_X_sub_C_of_isUnit_sub
      exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun z => fresh (z ▸ hb)))
    rw [prod_insert fresh,←Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ cop] at h
    obtain ⟨g,hg,t,ht,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨G,hG⟩ := component_tail hg
    obtain ⟨T,hT⟩ := ih ht
    refine ⟨G+T,?_⟩
    filter_upwards [hG,hT] with n hn hm
    simp [hn,hm]

omit [CharZero K] in
theorem annihilated_iff_solution (E : LinearRecurrence K) (f : ℕ→K) :
    aeval sequenceShift E.charPoly f = 0 ↔ E.IsSolution f := by
  rw [funext_iff]
  simp only [LinearRecurrence.charPoly,map_sub,map_sum,aeval_monomial,
    LinearMap.sub_apply,LinearMap.sum_apply,Module.End.mul_apply,Module.algebraMap_end_apply,
    Pi.sub_apply,Pi.smul_apply,Finset.sum_apply,one_smul,smul_eq_mul,shift_power,
    Pi.zero_apply,sub_eq_zero]
  rfl

theorem eventually_spectral_of_split (E : LinearRecurrence K) {f : ℕ→K}
    (sol : E.IsSolution f) (split : E.charPoly.Splits) : EventuallySpectral f := by
  classical
  have z := LinearMap.mem_ker.mpr ((annihilated_iff_solution E f).mpr sol)
  rw [split.eq_prod_roots_of_monic E.charPoly_monic,Finset.prod_multiset_map_count] at z
  exact product_tail _ _ z

#print axioms eventually_spectral_of_split
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
