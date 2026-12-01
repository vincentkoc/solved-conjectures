import Green51PartiallyDeterminedCoordinate
import Green51CompleteShearRelations

/-! # two-sided size estimates for a relation among the sampled coefficient rows -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

noncomputable def relationEvent (S : Finset I) : Finset (I → Kˣ×K) :=
  univ.filter fun x => ∑ i ∈ S,rowVector (x i) = 0

theorem relation_upper (S : Finset I) (ne : S.Nonempty) :
    (relationEvent (K := K) S).card ≤ Fintype.card (Kˣ×K)^(Fintype.card I-1) := by
  obtain ⟨i,hi⟩ := ne
  have bound := single_extension S i hi (rowVector (K := K)) (inj_vector (K := K)) (0 : K×K)
  refine (le_of_eq ?_).trans bound
  unfold relationEvent
  apply congrArg Finset.card
  let P := fun x : I → Kˣ×K => ∑ a ∈ S,rowVector (x a) = 0
  exact congrArg (fun d : DecidablePred P => @Finset.filter _ P d univ) (Subsingleton.elim _ _)

theorem bad_completion (S : Finset I) (i j : I) (hj : j ∈ S.erase i) :
    Fintype.card {x : I → Kˣ×K // (restVector S i x).1 = 0} ≤
      Fintype.card K * Fintype.card (Kˣ×K)^(Fintype.card I-1) := by
  classical
  have inj : Function.Injective (fun p : Kˣ×K => ((p.1:K),p.2)) := inj_vector
  have rate := partial_extension (S.erase i) j hj (fun p : Kˣ×K => (p.1:K)) Prod.snd inj 0
  have equiv : {x : I → Kˣ×K // (restVector S i x).1 = 0} ≃
      {x : I → Kˣ×K // ∑ a ∈ S.erase i,((x a).1:K) = 0} := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro x
    change (AddMonoidHom.fst K K) (∑ a ∈ S.erase i,rowVector (x a)) = 0 ↔ _
    rw [map_sum]
    <;> rfl
  rw [←Nat.card_eq_fintype_card]
  exact (Nat.card_congr equiv).le.trans rate

theorem relation_lower (S : Finset I) (i j : I) (hi : i ∈ S) (hj : j ∈ S.erase i) :
    (Fintype.card (Kˣ×K)-Fintype.card K)*Fintype.card (Kˣ×K)^(Fintype.card I-2) ≤
      (relationEvent (K := K) S).card := by
  classical
  let N := Fintype.card I
  let C := Fintype.card (Kˣ×K)
  let q := Fintype.card K
  let E := (relationEvent (K := K) S).card
  have nlarge : 2 ≤ N := by
    have distinct : i ≠ j := (mem_erase.mp hj).1.symm
    have card2 : ({i,j} : Finset I).card = 2 := by simp [distinct]
    exact card2 ▸ ({i,j} : Finset I).card_le_univ
  have pos : 0 < C := Fintype.card_pos
  have qle : q ≤ C := by
    change Fintype.card K ≤ Fintype.card (Kˣ×K)
    exact Fintype.card_le_of_injective (fun x : K => ((1:Kˣ),x)) (fun _ _ eq => congrArg Prod.snd eq)
  have good := completion_bound (K := K) S i hi
  have bad := bad_completion (K := K) S i j hj
  let P := fun x : I → Kˣ×K => (restVector S i x).1 = 0
  have split : Fintype.card {x // P x} + Fintype.card {x // ¬ P x} = C^N := by
    rw [Fintype.card_subtype_compl,Nat.add_sub_of_le (Fintype.card_subtype_le P),Fintype.card_fun]
  have ep : Fintype.card {x : I → Kˣ×K // ∑ a ∈ S,rowVector (x a) = 0} = E := by
    simpa only [E,relationEvent] using Fintype.card_subtype (fun x : I → Kˣ×K => ∑ a ∈ S,rowVector (x a) = 0)
  rw [ep] at good
  change Fintype.card {x // ¬ P x} ≤ E*C at good
  change Fintype.card {x // P x} ≤ q*C^(N-1) at bad
  have total : C^N ≤ q*C^(N-1)+E*C := split ▸ Nat.add_le_add bad good
  have first : C^N = C^(N-1)*C := by conv_lhs => rw [show N=N-1+1 by omega,pow_succ]
  have next : C^(N-1) = C^(N-2)*C := by conv_lhs => rw [show N-1=N-2+1 by omega,pow_succ]
  rw [first,next] at total
  have low : (C*C^(N-2))*C ≤ (q*C^(N-2)+E)*C := by
    simpa only [add_mul,mul_add,mul_assoc,mul_comm,mul_left_comm] using total
  have cancel := Nat.le_of_mul_le_mul_right low pos
  change (C-q)*C^(N-2) ≤ E
  rw [Nat.sub_mul]
  omega

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.relation_upper
#print axioms Green51EvenRelationCovers.bad_completion
#print axioms Green51EvenRelationCovers.relation_lower
