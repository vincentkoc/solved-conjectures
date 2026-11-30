import CunninghamJonesDyadicConjugacy

/-! The distinct local minimal polynomials divide the trinomial and have integral coefficients. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset
open scoped Polynomial Classical

noncomputable def rationalModel (j : ℕ) : ℚ_[2][X] := (limitForm j).map (Int.castRingHom ℚ_[2])

private theorem cast_comp : (algebraMap ℚ_[2] Dyadic).comp (Int.castRingHom ℚ_[2])=Int.castRingHom Dyadic :=
  Subsingleton.elim _ _

theorem rational_shape {j : ℕ} (hj : 0<j) : (rationalModel j).natDegree=j+1 := by
  have eq : (rationalModel j).map (algebraMap ℚ_[2] Dyadic)=model j := by
    simp [rationalModel,model,Polynomial.map_map,cast_comp]
  have size := (model_shape hj).1
  rwa [←eq,natDegree_map] at size

theorem local_properties {j : ℕ} (hj : 0<j) {f : ℚ_[2][X]} (mem : f∈localFactors j) :
    f.Monic ∧ Irreducible f ∧ f∣rationalModel j ∧ ∀ i, ‖f.coeff i‖≤1 := by
  obtain ⟨z,root,rfl⟩ := mem_image.mp mem
  have alg := Algebra.IsIntegral.isIntegral (R:=ℚ_[2]) z
  have mon := minpoly.monic alg
  have r := model_root (Multiset.mem_toFinset.mp root)
  have zle := small_root hj r
  refine ⟨mon,minpoly.irreducible alg,minpoly.dvd _ _ ?_,(spectralValue_le_one_iff mon).mp ?_⟩
  · simpa [rationalModel,aeval_def,eval₂_map,atRoot,cast_comp] using r
  · exact zle

theorem local_degrees {j : ℕ} (hj : 0<j) :
    ∑ f∈localFactors j,f.natDegree≤j+1 := by
  let S := localFactors j
  have properties {f} (hf : f∈S) := local_properties hj hf
  have product : (∏ f∈S,f) ∣ rationalModel j := by
    apply prod_dvd_of_coprime _ fun f hf => (properties hf).2.2.1
    intro a ha b hb ne
    apply (properties ha).2.1.coprime_iff_not_dvd.mpr
    exact fun dv => ne (eq_of_monic_of_associated (properties ha).1 (properties hb).1
      ((properties ha).2.1.associated_of_dvd (properties hb).2.1 dv))
  have nz : rationalModel j≠0 := by
    intro h
    have deg := rational_shape hj
    simp [h] at deg
  have bd := natDegree_le_of_dvd product nz
  rw [natDegree_prod_of_monic S (fun f => f) (fun f hf => (properties hf).1),rational_shape hj] at bd
  exact bd

#print axioms local_properties
#print axioms local_degrees
end CunninghamChain.JonesFactorCounting
