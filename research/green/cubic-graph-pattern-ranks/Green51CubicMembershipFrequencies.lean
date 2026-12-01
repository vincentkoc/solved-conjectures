import Green51PhysicalCubicHitWords
import Green51NonverticalPatternFrequencies
import Green51OddPolynomialCoverSpectrum

/-! # measuring the actual self-sumset membership vector -/

open scoped Pointwise

open Finset Green51FibreBalance Green51PunctureUnions Green51TwistedGraphs Green51CubicOmissions Green51QuarticGraphs Green51CompressedCubicRows
open scoped Pointwise Classical BigOperators

namespace Green51CubicRelationRanks

variable {K I : Type*} [Fintype I] [Field K] [Fintype K] [CharP K 2] [Algebra F K] [DecidableEq K]

theorem graph_derivative (f : K → K) (h y : K) :
    (h,y) ∈ graph f+graph f ↔ ∃ x,f x+f (x+h)=y := by
  classical
  constructor
  · intro ins
    obtain ⟨p,hp,s,hs,e⟩ := mem_add.mp ins
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    have eq : x+v=h := congrArg Prod.fst e
    refine ⟨x,?_⟩
    rw [←eq,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    exact congrArg Prod.snd e
  · rintro ⟨x,eq⟩
    exact mem_add.mpr ⟨(x,f x),mem_image.mpr ⟨x,mem_univ _,rfl⟩,
      (x+h,f (x+h)),mem_image.mpr ⟨_,mem_univ _,rfl⟩,
      Prod.ext (by change x+(x+h)=h;rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]) eq⟩

noncomputable def membershipWord (f : I → K → K) (p : K×K) (i : I) : F :=
  if p∈graph (f i)+graph (f i) then 1 else 0

theorem word_eq (u z : I → K) (L : K →ₗ[F] (I → K)) (h y : K) :
    membershipWord (fun i => shear (u i) (coord L i) (z i)) (h,y)=hitWord u z L h y := by
  funext i
  by_cases yes : ∃ x,shear (u i) (coord L i) (z i) x+shear (u i) (coord L i) (z i) (x+h)=y
  · simp [membershipWord,hitWord,graph_derivative,yes]
  · simp [membershipWord,hitWord,graph_derivative,yes]

noncomputable def frequency (f : I → K → K) (w : I → F) : ℝ :=
  ((kept (membershipWord f) w).card:ℝ)/
    (((Fintype.card K:ℝ)-1)*(Fintype.card K:ℝ))

theorem frequency_error (u z : I → K) (L : K →ₗ[F] (I → K)) (nu : ∀ i,u i≠0) (w : I → F) :
    |frequency (fun i => shear (u i) (coord L i) (z i)) w-
      Green51TwistedGraphs.mass (signal ((forms u).comp L) (rightMap u 0 0)) (w-parityVector K I)| ≤
      1/((Fintype.card K:ℝ)-1) := by
  classical
  have eq : membershipWord (fun i => shear (u i) (coord L i) (z i))=(fun p : K×K => hitWord u z L p.1 p.2) :=
    funext (fun p => word_eq u z L p.1 p.2)
  rw [frequency,eq,changed_count u z L nu]
  exact nonvertical_error (signal ((forms u).comp L) (rightMap u 0 0)) (w-parityVector K I)

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.graph_derivative
#print axioms Green51CubicRelationRanks.word_eq
#print axioms Green51CubicRelationRanks.frequency_error
