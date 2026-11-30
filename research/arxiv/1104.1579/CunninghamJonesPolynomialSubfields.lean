import Mathlib

/-! Lüroth generators are polynomials when the intermediate field contains a nonconstant polynomial. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial IntermediateField
open scoped RatFunc
noncomputable section
universe u
variable {K : Type u} [Field K]

theorem luroth_polynomial_generator (E : IntermediateField K K⟮X⟯) (hE : E≠⊥)
    (p : K[X]) (mon : p.Monic) (deg : 0<p.natDegree) (mem : algebraMap K[X] K⟮X⟯ p ∈ E) :
    ∃ v : K[X], algebraMap K[X] K⟮X⟯ v=RatFunc.Luroth.generator E := by
  let z : E := ⟨_,mem⟩
  let f := p.map (algebraMap K E) - C z
  let F := p.map (C : K →+* K[X]) - C p
  have monic_sub {L : Type u} [CommRing L] [Nontrivial L] (i : K →+* L) (a : L) :
      (p.map i-C a).Monic := by
    apply (mon.map i).sub_of_left
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by simpa [mon.natDegree_map] using deg))
  have eqf : aeval (RatFunc.X : K⟮X⟯) f=0 := by
    simp only [f,map_sub,aeval_C,aeval_map_algebraMap, RatFunc.aeval_X_left_eq_algebraMap]
    exact sub_self _
  let M := minpoly E (RatFunc.X : K⟮X⟯)
  have integral : IsIntegral E (RatFunc.X : K⟮X⟯) := ⟨f,monic_sub _ _,eqf⟩
  have dvd : M ∣ f := minpoly.dvd E _ eqf
  let i := algebraMap E K⟮X⟯
  let j := algebraMap K[X] K⟮X⟯
  have weights : f.map i=F.map j := by
    simp only [f,F,Polynomial.map_sub,Polynomial.map_map,Polynomial.map_C]
    congr 2
  have cf (k : ℕ) : IsIntegral K[X] (((M.coeff k : E) : K⟮X⟯)) := by
    change IsIntegral K[X] (i (M.coeff k))
    rw [←coeff_map]
    exact isIntegral_coeff_of_dvd F (M.map i) (monic_sub _ _) ((minpoly.monic integral).map i)
      (weights ▸ Polynomial.map_dvd i dvd) k
  apply IsIntegrallyClosed.isIntegral_iff.mp
  unfold RatFunc.Luroth.generator
  rw [dif_neg hE]
  exact cf _

#print axioms luroth_polynomial_generator
end
end CunninghamChain.JonesMonodromy
