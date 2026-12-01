import Green51PowerCancellationSubspace

/-! # the exact common-omission condition in odd binary degree -/

open scoped Pointwise

open Finset Green51FibreBalance Green51FrobeniusCubicOrbit Green51CubicRelationRanks Green51TwistedGraphs Green51PunctureUnions Green51QuarticGraphs
open scoped Pointwise Classical

namespace Green51PowerSubspaceCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem physical_count (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) (w : I → F) :
    (kept (membershipWord (fun i => polynomial (u i) (b i) (z i) (e+2))) w).card =
      (kept (joint (·^degree e) (reciprocalMap u b) (rightMap u 0 0)) (w-parityVector K I)).card := by
  have actual : membershipWord (fun i => polynomial (u i) (b i) (z i) (e+2)) =
      fun p : K×K => hitWord u z (shears b (e+2)) p.1 p.2 := by
    funext p
    simpa only [polynomial_eq] using word_eq u z (shears b (e+2)) p.1 p.2
  rw [actual,changed_count u z (shears b (e+2)) nu,signal_eq]

theorem odd_cancel_iff {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m)
    (u b z : I → K) (nu : ∀ i,u i≠0) (e : ℕ) :
    (∃ p : K×K,p.1≠0 ∧ ∀ i,p∉graph (polynomial (u i) (b i) (z i) (e+2))+graph (polynomial (u i) (b i) (z i) (e+2))) ↔
    ∃ h : K,h≠0 ∧ h^degree e∈cancellationSpace (reciprocalMap u b) (rightMap u 0 0) := by
  have parity : parityVector K I=0 := by
    funext i
    change Algebra.trace F K 1+1=0
    rw [Green51CubicOmissions.odd_trace dim odd,CharTwo.add_self_eq_zero]
  have cq : (1:ℝ)<Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have den : 0<((Fintype.card K:ℝ)-1)*(Fintype.card K:ℝ) := by positivity
  rw [←physical_zero,frequency,div_pos_iff_of_pos_right den,Nat.cast_pos,physical_count u b z nu e,parity,sub_zero,Finset.card_pos]
  constructor
  · rintro ⟨⟨h,y⟩,mem⟩
    obtain ⟨nh,eq⟩ := (mem_kept _ _ _).mp mem
    exact ⟨h,nh,(cancelled_iff _ _ _).mp ⟨y,eq⟩⟩
  · rintro ⟨h,nh,ins⟩
    obtain ⟨y,hy⟩ := (cancelled_iff _ _ _).mpr ins
    exact ⟨(h,y),(mem_kept _ _ _).mpr ⟨nh,hy⟩⟩

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.physical_count
#print axioms Green51PowerSubspaceCovers.odd_cancel_iff
