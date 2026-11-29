import HosoyaFrequencyAlgebra

/-! Sampling a finite exponential polynomial along an arbitrary arithmetic progression. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section
variable {K : Type*} [Field K]

def sampleSpectrum (r d : ℕ) (F : FrequencyAlgebra K) : FrequencyAlgebra K :=
  F.coeff.sum fun a p => MonoidAlgebra.single (a^d) (C (a^r)*p.comp (C (r:K)+C (d:K)*X))

theorem sample_moment (F : FrequencyAlgebra K) (r d n : ℕ) :
    momentHom n (sampleSpectrum r d F)=momentHom (r+d*n) F := by
  classical
  rw [momentHom_eq F]
  simp only [sampleSpectrum,Finsupp.sum,map_sum,momentHom,MonoidAlgebra.liftNCRingHom_single,
    coe_evalRingHom,powMonoidHom_apply,eval_mul,eval_C,eval_comp,eval_add,eval_X,polyMoment]
  apply sum_congr rfl
  intro a _
  push_cast
  rw [pow_add,pow_mul]
  ring

theorem sample_support [DecidableEq K] (F : FrequencyAlgebra K) {r : ℕ} (rp : 0<r) (d : ℕ) :
    (sampleSpectrum r d F).coeff.support ⊆ (F.coeff.support.erase 0).image (fun x => x^d) := by
  classical
  intro x hx
  by_contra miss
  apply Finsupp.mem_support_iff.mp hx
  simp only [sampleSpectrum,Finsupp.sum,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro a ha
  by_cases z : a=0
  · simp [z,zero_pow rp.ne']
  · have ne : a^d≠x := fun e => miss (mem_image.mpr ⟨a,mem_erase.mpr ⟨z,ha⟩,e⟩)
    simp [ne]

#print axioms sample_moment
#print axioms sample_support
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
