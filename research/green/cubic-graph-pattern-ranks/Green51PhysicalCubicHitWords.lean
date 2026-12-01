import Green51CubicRowSignatures
import Green51CubicCharacterProfile
import Green51NonverticalPatternFrequencies

/-! # hit signatures in the actual graph self-sumsets -/

open scoped Pointwise

open Finset Green51FibreBalance Green51TwistedGraphs Green51CubicOmissions Green51QuarticGraphs Green51CompressedCubicRows
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

variable {K I : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def coord (L : K →ₗ[F] (I → K)) (i : I) : K →+ K :=
  ((LinearMap.proj i).comp L).toAddMonoidHom

noncomputable def hitWord (u z : I → K) (L : K →ₗ[F] (I → K)) (h y : K) (i : I) : F :=
  if ∃ x,shear (u i) (coord L i) (z i) x+shear (u i) (coord L i) (z i) (x+h)=y then 1 else 0

theorem hit_word_eq (u z : I → K) (L : K →ₗ[F] (I → K)) (nu : ∀ i,u i≠0) {h : K} (nh : h≠0) (y : K) :
    hitWord u z L h y=flag u (coord L) h y := by
  ext i
  by_cases one : flag u (coord L) h y i=1
  · simp only [hitWord,if_pos ((flag_hit u z (coord L) h y i (nu i) nh).mp one),one]
  · have zero := ((by decide : ∀ v:F,v=0 ∨ v=1) _).resolve_right one
    simp only [hitWord,if_neg (one ∘ (flag_hit u z (coord L) h y i (nu i) nh).mpr),zero]

noncomputable def parityVector (K : Type*) [Field K] [CharP K 2] [Algebra F K] (I : Type*) : I → F :=
  fun _ => Algebra.trace F K 1+1

theorem flag_as_signal (u : I → K) (L : K →ₗ[F] (I → K)) {h : K} (nh : h≠0) (t : K) :
    flag u (coord L) h (t*h^3)=signal ((forms u).comp L) (rightMap u 0 0) (h,t)+parityVector K I := by
  ext i
  rw [row_flag u (coord L) nh]
  change (rightMap u 0 0 t) i+(Algebra.trace F K ((0+((L h) i))/(u i*h^3))+Algebra.trace F K 1+1) =
    (Algebra.trace F K (((L h) i/u i)*(h⁻¹)^3)+(rightMap u 0 0 t) i)+(Algebra.trace F K 1+1)
  rw [zero_add,div_mul_eq_div_div,div_eq_mul_inv ( (L h) i/u i),inv_pow]
  abel

theorem changed_count (u z : I → K) (L : K →ₗ[F] (I → K)) (nu : ∀ i,u i≠0) (w : I → F) :
    (kept (fun p : K×K => hitWord u z L p.1 p.2) w).card =
    (kept (signal ((forms u).comp L) (rightMap u 0 0)) (w-parityVector K I)).card := by
  classical
  have equiv {h : K} (nh : h≠0) (t : K) : hitWord u z L h (t*h^3)=w ↔
      signal ((forms u).comp L) (rightMap u 0 0) (h,t)=w-parityVector K I := by
    rw [hit_word_eq u z L nu nh,flag_as_signal u L nh,eq_sub_iff_add_eq]
  refine Finset.card_bij' (fun p _ => (p.1,p.2/p.1^3)) (fun p _ => (p.1,p.2*p.1^3)) ?_ ?_ ?_ ?_
  · rintro ⟨h,y⟩ hp
    obtain ⟨nh,hw⟩ := (mem_kept _ _ _).mp hp
    apply (mem_kept _ _ _).mpr
    refine ⟨nh,(equiv nh _).mp ?_⟩
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ nh)]
  · rintro ⟨h,t⟩ hp
    obtain ⟨nh,hw⟩ := (mem_kept _ _ _).mp hp
    exact (mem_kept _ _ _).mpr ⟨nh,(equiv nh _).mpr hw⟩
  · rintro ⟨h,y⟩ hp
    exact Prod.ext rfl (div_mul_cancel₀ _ (pow_ne_zero _ ((mem_kept _ _ _).mp hp).1))
  · rintro ⟨h,t⟩ hp
    exact Prod.ext rfl (mul_div_cancel_right₀ _ (pow_ne_zero _ ((mem_kept _ _ _).mp hp).1))

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.hit_word_eq
#print axioms Green51CubicRelationRanks.flag_as_signal
#print axioms Green51CubicRelationRanks.changed_count
