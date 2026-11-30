import Mathlib

/-! A polynomial in the rational function field of a polynomial generator is a polynomial composition. -/
namespace CunninghamChain.JonesMonodromy
open IntermediateField Polynomial
open scoped RatFunc
noncomputable section
variable {K : Type*} [Field K]

theorem polynomial_composition_of_generator (E : IntermediateField K K⟮X⟯) (hE : E≠⊥)
    (p v : K[X]) (gen : algebraMap K[X] K⟮X⟯ v=RatFunc.Luroth.generator E)
    (mem : algebraMap K[X] K⟮X⟯ p∈E) : ∃ u : K[X], p=u.comp v := by
  let j := algebraMap K[X] K⟮X⟯
  let z : E := ⟨_,mem⟩
  let w := (RatFunc.Luroth.algEquiv hE).symm z
  have nonconst : v.natDegree≠0 := by
    intro h
    apply RatFunc.Luroth.generator_spec hE
    refine ⟨v.coeff 0,?_⟩
    rw [←gen,eq_C_of_natDegree_eq_zero h]
    simp
  have ev (a : K[X]) : aeval (RatFunc.Luroth.generator E) a=j (a.comp v) := by
    rw [←gen,←RatFunc.aeval_X_left_eq_algebraMap,←aeval_comp,RatFunc.aeval_X_left_eq_algebraMap]
  have nonzero : w.denom.comp v≠0 := by
    rw [ne_eq,comp_eq_zero_iff,not_or]
    refine ⟨w.denom_ne_zero,fun h => nonconst ?_⟩
    simpa using congrArg natDegree h.2
  have eq : j p=j (w.num.comp v)/j (w.denom.comp v) := by
    have e := RatFunc.Luroth.algEquiv_apply hE w
    change ((RatFunc.Luroth.algEquiv hE) ((RatFunc.Luroth.algEquiv hE).symm z) : K⟮X⟯)=_ at e
    simpa only [AlgEquiv.apply_symm_apply,ev] using e
  have mult : p*(w.denom.comp v)=w.num.comp v := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul]
    exact (eq_div_iff (fun h => nonzero (RatFunc.algebraMap_injective K (h.trans (map_zero j).symm)))).mp eq
  have dvd : w.denom.comp v ∣ w.num.comp v := ⟨p,by rw [←mult,mul_comm]⟩
  have unit : IsUnit (w.denom.comp v) :=
    (w.isCoprime_num_denom.symm.map (compRingHom v)).isUnit_of_dvd dvd
  have hd := natDegree_eq_zero_of_isUnit unit
  rw [natDegree_comp] at hd
  have den : w.denom=1 := w.monic_denom.natDegree_eq_zero.mp ((Nat.mul_eq_zero.mp hd).resolve_right nonconst)
  exact ⟨w.num,by simpa [den] using mult⟩

#print axioms polynomial_composition_of_generator
end
end CunninghamChain.JonesMonodromy
