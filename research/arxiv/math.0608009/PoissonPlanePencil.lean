import PoissonPlaneLowDegree

/-! Every nonzero linear combination of the coordinate images constrains a counterexample. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K]

noncomputable def combination (s t : K) : Plane K := MvPolynomial.C s * px + MvPolynomial.C t * py

noncomputable def linearChange (s t u v : K) : Plane K →ₐ[K] Plane K :=
  MvPolynomial.aeval (Sum.elim (fun _ => combination s t) (fun _ => combination u v))

theorem change_coords (s t u v : K) :
    linearChange s t u v px = combination s t ∧ linearChange s t u v py = combination u v := by
  simp [linearChange,px,py]

theorem linearChange_bijective {s t u v : K} (det : s*v-t*u=1) :
    Function.Bijective (linearChange s t u v) := by
  have pair (a b c d a' b' c' d' : K) (h : a*a'+b*c'=1) (i : a*b'+b*d'=0)
      (j : c*a'+d*c'=0) (k : c*b'+d*d'=1) :
      (linearChange a' b' c' d').comp (linearChange a b c d) = AlgHom.id K _ := by
    apply plane_ext
    · simp only [AlgHom.comp_apply,(change_coords a b c d).1,combination,map_add,map_mul,
        MvPolynomial.algHom_C,(change_coords a' b' c' d').1,(change_coords a' b' c' d').2,
        AlgHom.id_apply,MvPolynomial.algebraMap_eq,combination]
      have h' := congrArg (MvPolynomial.C (σ:=Fin 1 ⊕ Fin 1)) h
      have i' := congrArg (MvPolynomial.C (σ:=Fin 1 ⊕ Fin 1)) i
      simp only [map_add,map_mul,map_one,map_zero] at h' i'
      linear_combination px*h' + py*i'
    · simp only [AlgHom.comp_apply,(change_coords a b c d).2,combination,map_add,map_mul,
        MvPolynomial.algHom_C,(change_coords a' b' c' d').1,(change_coords a' b' c' d').2,
        AlgHom.id_apply,MvPolynomial.algebraMap_eq,combination]
      have j' := congrArg (MvPolynomial.C (σ:=Fin 1 ⊕ Fin 1)) j
      have k' := congrArg (MvPolynomial.C (σ:=Fin 1 ⊕ Fin 1)) k
      simp only [map_add,map_mul,map_one,map_zero] at j' k'
      linear_combination px*j' + py*k'
  have left := pair s t u v v (-t) (-u) s (by linear_combination det) (by ring) (by ring)
    (by linear_combination det)
  have right := pair v (-t) (-u) s s t u v (by linear_combination det) (by ring) (by ring)
    (by linear_combination det)
  exact ⟨(show Function.LeftInverse (linearChange v (-t) (-u) s) (linearChange s t u v)
    from fun p => DFunLike.congr_fun left p).injective,
    (show Function.RightInverse (linearChange v (-t) (-u) s) (linearChange s t u v)
    from fun p => DFunLike.congr_fun right p).surjective⟩

theorem linearChange_poisson [CharZero K] (φ : Plane K →ₐ[K] Plane K) (h : IsPoissonEndomorphism φ)
    {s t u v : K} (det : s*v-t*u=1) : IsPoissonEndomorphism (φ.comp (linearChange s t u v)) := by
  rw [canonical_bracket] at h ⊢
  let F := coords (φ px)
  let G := coords (φ py)
  have c (z : K) : coords (φ (MvPolynomial.C z)) = C (C z) := by simp [coords]
  have calcX (a b : K) : coords (φ (combination a b)) = C (C a)*F + C (C b)*G := by
    simp only [combination,map_add,map_mul,c,F,G]
  rw [AlgHom.comp_apply,AlgHom.comp_apply,(change_coords s t u v).1,
    (change_coords s t u v).2,calcX,calcX]
  change jacobian F G = 1 at h
  have expr : jacobian (C (C s)*F + C (C t)*G) (C (C u)*F + C (C v)*G) =
      C (C (s*v-t*u)) * jacobian F G := by
    simp [jacobian,Derivation.leibniz,dx_C,derivative_mul,smul_eq_mul]
    ring
  rw [expr,det,h,map_one,map_one,mul_one]

theorem pencil_counterexample [CharZero K] (φ : Plane K →ₐ[K] Plane K)
    (h : IsPoissonEndomorphism φ) (bad : ¬ Function.Bijective φ)
    (s t : K) (nonzero : s ≠ 0 ∨ t ≠ 0) :
    let P := coords (φ (combination s t))
    1 < P.natDegree ∧ ∃ (q : ℕ) (c : K) (T : K[X]),
      q.Prime ∧ q ∣ P.natDegree ∧ c ≠ 0 ∧ P.leadingCoeff = C c * T^q := by
  obtain ⟨u,v,det⟩ : ∃ u v : K, s*v-t*u=1 := by
    rcases nonzero with hs | ht
    · exact ⟨0,s⁻¹,by simp [hs]⟩
    · exact ⟨-t⁻¹,0,by simp [ht]⟩
  let ψ := φ.comp (linearChange s t u v)
  have hp := linearChange_poisson φ h det
  have bn : ¬Function.Bijective ψ := fun yes => bad
    ((Function.Bijective.of_comp_iff φ (linearChange_bijective det)).mp yes)
  have deg : 1 < (coords (ψ px)).natDegree := by
    by_contra! le
    exact bn (low_degree_bijective ψ hp (.inl le))
  have power := original_leading_power ψ hp deg
  simpa only [ψ,AlgHom.comp_apply,(change_coords s t u v).1] using And.intro deg power

#print axioms Arxiv.«math.0608009».LeadingCoordinates.change_coords
#print axioms Arxiv.«math.0608009».LeadingCoordinates.linearChange_bijective
#print axioms Arxiv.«math.0608009».LeadingCoordinates.linearChange_poisson
#print axioms Arxiv.«math.0608009».LeadingCoordinates.pencil_counterexample

end Arxiv.«math.0608009».LeadingCoordinates
