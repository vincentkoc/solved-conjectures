import Green51PowerOrbitCoverRealization
import Green51BinaryPowerOrbitFibres

/-! # simultaneous trace equations for uncovered graph sums -/

open scoped Pointwise

open Finset Green51FibreBalance Green51FrobeniusCubicOrbit Green51CubicRelationRanks
open Green51QuarticGraphs Green51TwistedGraphs Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical Pointwise

namespace Green51RandomCubicWindow

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem joint_trace (u b : I → K) (e : ℕ) (h y : K) (i : I) :
    joint (·^degree e) (reciprocalMap u b) (rightMap u 0 0) (h,y) i =
      Algebra.trace F K ((b i/u i)*h^degree e + y/u i) := by
  change Algebra.trace F K ((b i/u i)*h^degree e) +
    Algebra.trace F K ((y+(0:K)*0+(0:K)*0^2)/u i) = _
  simp [map_add]

theorem omission_shifted (u b z : I → K) (nu : ∀ i,u i ≠ 0) (e : ℕ) :
    ¬ Covers u b z (e+2) ↔ ∃ s ∈ orbit K (degree e),∃ y : K,∀ i,
      Algebra.trace F K ((b i/u i)*s + y/u i) = -(Algebra.trace F K 1+1) := by
  classical
  have split : ¬ Covers u b z (e+2) ↔ ∃ p : K×K,p.1≠0 ∧ ∀ i,
      p∉Green51PunctureUnions.graph (polynomial (u i) (b i) (z i) (e+2))+
        Green51PunctureUnions.graph (polynomial (u i) (b i) (z i) (e+2)) := by
    simp [Covers]
  have cq : (1:ℝ)<Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have den : 0<((Fintype.card K:ℝ)-1)*(Fintype.card K:ℝ) := by positivity
  rw [split,←physical_zero,frequency,div_pos_iff_of_pos_right den,Nat.cast_pos,
    Green51PowerSubspaceCovers.physical_count u b z nu e,Finset.card_pos]
  constructor
  · rintro ⟨⟨h,y⟩,ins⟩
    obtain ⟨pos,eq⟩ := (mem_kept _ _ _).mp ins
    refine ⟨h^degree e,mem_image.mpr ⟨Units.mk0 h pos,mem_univ _,rfl⟩,y,fun i => ?_⟩
    simpa only [joint_trace,zero_sub,Pi.neg_apply,parityVector] using congrFun eq i
  · rintro ⟨s,hs,y,test⟩
    obtain ⟨h,_,rfl⟩ := mem_image.mp hs
    refine ⟨((h:K),y),(mem_kept _ _ _).mpr ⟨h.ne_zero,funext fun i => ?_⟩⟩
    simpa only [joint_trace,zero_sub,Pi.neg_apply,parityVector] using test i

theorem omission {m : ℕ} (hm : 2 ≤ m) (card : Fintype.card K=2^m) (u b z : I → K)
    (nu : ∀ i,u i ≠ 0) (e : ℕ) :
    ¬ Covers u b z e ↔ ∃ s ∈ orbit K (2^(e+m)-3),∃ y : K,∀ i,
      Algebra.trace F K ((b i/u i)*s + y/u i) = -(Algebra.trace F K 1+1) := by
  have shift : e+m-2+2=e+m := by omega
  have same : Covers u b z (e+m-2+2) ↔ Covers u b z e := by
    rw [shift]
    simp only [Covers,periodic m e card]
  rw [←same,omission_shifted u b z nu,degree,shift]

end Green51RandomCubicWindow

#print axioms Green51RandomCubicWindow.joint_trace
#print axioms Green51RandomCubicWindow.omission_shifted
#print axioms Green51RandomCubicWindow.omission
