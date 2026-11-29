import HosoyaFrequencyDescent
import HosoyaFrequencyAlgebra
import HosoyaComplexFrequencyClasses

/-! Transfer a finite constant-amplitude spectrum to its field of values after sampling. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem descend_constant_spectrum (ι : K →+* ℂ) (F : FrequencyAlgebra ℂ)
    (const : ∀ x∈F.coeff.support, F.coeff x=C ((F.coeff x).eval 0))
    (nz : ∀ x∈F.coeff.support, x≠0) (inj : Set.InjOn logClass (F.coeff.support : Set ℂ))
    (ratios : ∀ x∈F.coeff.support, ∀ y∈F.coeff.support, ∃ z : K, ι z=x/y)
    {T : ℕ} (tp : 0<T) (div : F.coeff.support.card ∣ T)
    (f : ℕ→K) (val : ∀ n, momentHom n F=ι (f n)) :
    ∃ H : FrequencyAlgebra K, ∀ n : ℕ, momentHom n H=f (T*n) := by
  classical
  let S := F.coeff.support
  let a (i : Fin S.card) : ℂ := (S.equivFin.symm i).val
  let c (i : Fin S.card) : ℂ := (F.coeff (a i)).eval 0
  have mem (i : Fin S.card) : a i∈S := (S.equivFin.symm i).property
  have ai : Function.Injective a := Subtype.val_injective.comp S.equivFin.symm.injective
  have active (i : Fin S.card) : c i≠0 := by
    intro zero
    apply Finsupp.mem_support_iff.mp (mem i)
    change (F.coeff (a i)).eval 0=0 at zero
    simpa only [zero,map_zero] using const (a i) (mem i)
  have expand (n : ℕ) : ι (f n)=∑ i, c i*(a i)^n := by
    rw [←val,momentHom_eq]
    change (∑ x∈S, x^n*(F.coeff x).eval (n:ℂ))=_
    rw [←Finset.sum_coe_sort]
    rw [←Equiv.sum_comp S.equivFin.symm]
    apply sum_congr rfl
    intro i _
    change a i^n*(F.coeff (a i)).eval (n:ℂ)=c i*a i^n
    rw [const _ (mem i),eval_C,mul_comm]
  obtain ⟨q,hq⟩ := div
  have powers (i : Fin S.card) : ∃ z : K, ι z=a i^T := by
    obtain ⟨z,hz⟩ := frequency_powers_in_range ι a c ai (fun i => nz _ (mem i)) active
      (fun i j => ratios _ (mem i) _ (mem j)) f expand i
    exact ⟨z^q,by rw [map_pow,hz,←pow_mul,hq]⟩
  choose roots hr using powers
  have ri : Function.Injective roots := by
    intro i j same
    apply ai
    apply inj (mem i) (mem j)
    apply (logClass_eq_iff_power (nz _ (mem i)) (nz _ (mem j))).mpr
    exact ⟨T,tp,by rw [←hr,←hr,same]⟩
  have sampled (n : ℕ) : ι (f (T*n))=∑ i, c i*(ι (roots i))^n := by
    simpa only [hr,pow_mul] using expand (T*n)
  obtain ⟨b,hb⟩ := amplitudes_in_range ι roots c ri (fun n => f (T*n)) sampled
  refine ⟨∑ i, MonoidAlgebra.single (roots i) (C (b i)),?_⟩
  intro n
  apply ι.injective
  simp only [map_sum,momentHom,MonoidAlgebra.liftNCRingHom_single,coe_evalRingHom,
    eval_C,powMonoidHom_apply,map_mul,map_pow,hb,sampled]

#print axioms descend_constant_spectrum
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
