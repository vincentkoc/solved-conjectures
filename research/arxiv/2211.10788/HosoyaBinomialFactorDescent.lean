import HosoyaNonsplitAmplitudes
import HosoyaTransverseConfinement
import HosoyaSampledSpectrumDescent

/-! Descent on a fixed set of frequencies with controlled transverse ratios. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem binomial_factors_descend {W : Type*} [AddCommGroup W] [Module ℚ W]
    (ι : K →+* ℂ) (π : FrequencySpace →ₗ[ℚ] W) (E : Finset ℂ)
    (nz : ∀ x∈E, x≠0) (inj : Set.InjOn logClass (E : Set ℂ))
    (ratios : ∀ x∈E, ∀ y∈E, π (logClass x)=π (logClass y) → ∃ z : K, ι z=x/y)
    (F G : FrequencyAlgebra ℂ) (fs : F.coeff.support⊆E) (gs : G.coeff.support⊆E)
    (fg : ∀ a∈F.coeff.support, ∀ b∈G.coeff.support, a*b∈E)
    {u v A B : ℂ} (hu : u∈E) (hv : v∈E) (uv : π (logClass u)=π (logClass v))
    (nonzero : ∀ n : ℕ, A*u^n+B*v^n≠0)
    (f g : ℕ→K) (fv : ∀ n, momentHom n F=ι (f n)) (gv : ∀ n, momentHom n G=ι (g n))
    (prod : ∀ n : ℕ, ι (f n)*ι (g n)=A*u^n+B*v^n) {T : ℕ} (tp : 0<T)
    (fd : F.coeff.support.card∣T) (gd : G.coeff.support.card∣T) :
    (∃ H : FrequencyAlgebra K, ∀ n, momentHom n H=f (T*n)) ∧
      (∃ H : FrequencyAlgebra K, ∀ n, momentHom n H=g (T*n)) := by
  classical
  have eq := frequency_product_of_moments F G (nz u hu) (nz v hv) (fun a ha => nz a (fs ha))
    (fun a ha => nz a (gs ha)) (fun n => by rw [fv,gv,prod])
  have amps := constant_amplitudes_of_binomial_product F G nonzero eq
  have f0 : F≠0 := by
    intro z
    have e := prod 0
    rw [←fv,z,map_zero,zero_mul] at e
    exact nonzero 0 e.symm
  have g0 : G≠0 := by
    intro z
    have e := prod 0
    rw [←gv,z,map_zero,mul_zero] at e
    exact nonzero 0 e.symm
  have support_ne {H : FrequencyAlgebra ℂ} (ne : H≠0) : H.coeff.support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro empt
    apply ne
    ext x
    simp [empt]
  have active {H : FrequencyAlgebra ℂ} (amp : ∀ a∈H.coeff.support, H.coeff a=C ((H.coeff a).eval 0))
      (a : ℂ) (ha : a∈H.coeff.support) : (H.coeff a).eval 0≠0 := by
    intro z
    apply Finsupp.mem_support_iff.mp ha
    rw [amp a ha,z,map_zero]
  have af (a : ℂ) (ha : a∈F.coeff.support) := (amps a (nz a (fs ha))).1
  have ag (a : ℂ) (ha : a∈G.coeff.support) := (amps a (nz a (gs ha))).2
  have cf := one_transverse_class π F G E nz inj fs gs fg (active af) (active ag)
    (support_ne g0) hu hv uv eq
  have cg := one_transverse_class π G F E nz inj gs fs
    (fun a ha b hb => mul_comm a b ▸ fg b hb a ha) (active ag) (active af)
    (support_ne f0) hu hv uv ((mul_comm G F).trans eq)
  exact ⟨descend_constant_spectrum ι F af (fun a ha => nz a (fs ha)) (inj.mono fs)
      (fun a ha b hb => ratios a (fs ha) b (fs hb) (cf a ha b hb)) tp fd f fv,
    descend_constant_spectrum ι G ag (fun a ha => nz a (gs ha)) (inj.mono gs)
      (fun a ha b hb => ratios a (gs ha) b (gs hb) (cg a ha b hb)) tp gd g gv⟩

#print axioms binomial_factors_descend
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
