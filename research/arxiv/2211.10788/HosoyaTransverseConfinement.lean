import HosoyaTransverseExponents
import HosoyaBinomialSupportWidth
import HosoyaFrequencyEncoding

/-! Each factor of a two-frequency product has a single transverse logarithm class. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section

theorem one_transverse_class {W : Type*} [AddCommGroup W] [Module ℚ W]
    (π : FrequencySpace →ₗ[ℚ] W) (F G : FrequencyAlgebra ℂ) (s : Finset ℂ)
    (nz : ∀ x∈s, x≠0) (inj : Set.InjOn logClass (s : Set ℂ))
    (fs : F.coeff.support ⊆ s) (gs : G.coeff.support ⊆ s)
    (fg : ∀ a∈F.coeff.support, ∀ b∈G.coeff.support, a*b∈s)
    (fn : ∀ a∈F.coeff.support, (F.coeff a).eval 0≠0)
    (gn : ∀ a∈G.coeff.support, (G.coeff a).eval 0≠0) (neG : G.coeff.support.Nonempty)
    {u v A B : ℂ} (hu : u∈s) (hv : v∈s) (uv : π (logClass u)=π (logClass v))
    (prod : F*G=MonoidAlgebra.single u (C A)+MonoidAlgebra.single v (C B)) :
    ∀ a∈F.coeff.support, ∀ b∈F.coeff.support, π (logClass a)=π (logClass b) := by
  classical
  obtain ⟨e,t,ei,_,add,sep⟩ := transverse_exponents s nz inj π
  have eq := encode_product F G e t 0 (fun a ha b hb => add a (fs ha) b (gs hb) (fg a ha b hb))
  rw [prod,map_add,encode_single,encode_single,eval_C,eval_C] at eq
  have coeffF (a : ℂ) (ha : a∈F.coeff.support) : (encode e 0 F).coeff (e a)≠0 :=
    encode_coeff F e 0 (ei.mono fs) ha ▸ fn a ha
  have nonzero : encode e 0 G ≠ 0 := by
    obtain ⟨b,hb⟩ := neG
    intro zero
    have eqb := encode_coeff G e 0 (ei.mono gs) hb
    rw [zero] at eqb
    exact gn b hb (by simpa using eqb.symm)
  intro a ha b hb
  by_contra ne
  have higher := sep _ hu _ hv uv _ (fs ha) _ (fs hb) ne
  have bound := factor_support_width nonzero eq.symm (coeffF a ha) (coeffF b hb)
  have reverse := factor_support_width nonzero eq.symm (coeffF b hb) (coeffF a ha)
  simp only [abs_eq_max_neg] at higher
  omega

#print axioms one_transverse_class
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
