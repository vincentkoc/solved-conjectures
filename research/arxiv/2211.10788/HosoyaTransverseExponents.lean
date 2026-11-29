import HosoyaComplexFrequencyClasses
import HosoyaTransverseWeights

/-! Polynomial exponents preserving products and transverse separation of complex frequencies. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Finset
noncomputable section

theorem transverse_exponents {W : Type*} [AddCommGroup W] [Module ℚ W]
    (s : Finset ℂ) (nz : ∀ z∈s, z≠0) (inj : Set.InjOn logClass (s : Set ℂ))
    (π : FrequencySpace →ₗ[ℚ] W) :
    ∃ e t : ℂ → ℕ, Set.InjOn e (s : Set ℂ) ∧ Set.InjOn t (s : Set ℂ) ∧
      (∀ x∈s, ∀ y∈s, x*y∈s → t (x*y)=e x+e y) ∧
      ∀ u∈s, ∀ v∈s, π (logClass u)=π (logClass v) →
        ∀ a∈s, ∀ b∈s, π (logClass a)≠π (logClass b) →
          |(t u:ℤ)-t v| < |(e a:ℤ)-e b| := by
  classical
  obtain ⟨w,wi,add,sep⟩ := transverse_integer_weights (s.image logClass) π
  let raw (x : ℂ) := w (logClass x)
  let L : ℤ := ∑ x∈s, |raw x|
  have lp : 0≤L := sum_nonneg (fun x _ => abs_nonneg _)
  let enc (k : ℤ) (x : ℂ) := (raw x+k*L).toNat
  have cast (k : ℤ) (kp : 1≤k) {x : ℂ} (hx : x∈s) : (enc k x:ℤ)=raw x+k*L := by
    apply Int.toNat_of_nonneg
    have abs : |raw x| ≤ L := single_le_sum (fun y _ => abs_nonneg (raw y)) hx
    nlinarith [neg_le_abs (raw x),mul_nonneg (sub_nonneg.mpr kp) lp]
  have mem {x : ℂ} (hx : x∈s) := mem_image_of_mem logClass hx
  have one (k : ℤ) (kp : 1≤k) : Set.InjOn (enc k) (s : Set ℂ) := by
    intro a ha b hb eq
    have same := congrArg (fun n : ℕ => (n:ℤ)) eq
    rw [cast _ kp ha,cast _ kp hb] at same
    exact inj ha hb (wi (mem ha) (mem hb) (add_right_cancel same))
  refine ⟨enc 1,enc 2,one 1 le_rfl,one 2 (by decide),?_,?_⟩
  · intro x hx y hy hxy
    have cm := logClass_mul (nz _ hx) (nz _ hy)
    have relation := add _ (mem hx) _ (mem hy) (cm ▸ mem hxy)
    apply Nat.cast_injective (R:=ℤ)
    rw [Nat.cast_add,cast 2 (by decide) hxy,cast 1 le_rfl hx,cast 1 le_rfl hy]
    dsimp [raw]
    rw [cm,relation]
    ring
  · intro u hu v hv eq a ha b hb ne
    rw [cast 2 (by decide) hu,cast 2 (by decide) hv,cast 1 le_rfl ha,cast 1 le_rfl hb]
    simpa [raw] using sep _ (mem hu) _ (mem hv) eq _ (mem ha) _ (mem hb) ne

#print axioms transverse_exponents
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
