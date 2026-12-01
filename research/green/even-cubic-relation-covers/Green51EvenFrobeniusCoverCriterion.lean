import Green51FrobeniusImageRelations

/-! # an odd binary relation characterizes coverage in even binary degree -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem even_target {m : ℕ} (dim : Module.finrank F K = m) (ev : Even m) :
    -Green51CubicRelationRanks.parityVector K I = (fun _ => (1:F)) := by
  have tr : Algebra.trace F K 1 = 0 := by
    have s := Algebra.trace_algebraMap (R := F) (S := K) (1:F)
    rw [map_one,dim] at s
    obtain ⟨j,hj⟩ := ev
    rw [s,hj,add_nsmul,CharTwo.add_self_eq_zero]
  funext i
  change -(Algebra.trace F K 1 + 1) = 1
  rw [tr,zero_add]
  decide

theorem even_coverage {m : ℕ} (dim : Module.finrank F K = m) (ev : Even m)
    (u b z : I → K) (nu : ∀ i,u i ≠ 0) (e : ℕ)
    (room : 2*(Module.finrank F (modelMap u b).range+3)+6*Nat.sqrt m ≤ m) :
    Covers u b z e ↔ ∃ S : Finset I, Odd S.card ∧
      (∑ i ∈ S, (u i)⁻¹) = 0 ∧ (∑ i ∈ S, b i/u i) = 0 := by
  classical
  have card : Fintype.card K = 2^m := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have model := rank_omission m card u b z nu room e
  have cover : Covers u b z e ↔ ¬ (∃ p : K×K,p.1 ≠ 0 ∧ ∀ i,
      p ∉ Green51PunctureUnions.graph (polynomial (u i) (b i) (z i) e) +
        Green51PunctureUnions.graph (polynomial (u i) (b i) (z i) e)) := by
    constructor
    · rintro full ⟨p,nh,miss⟩
      obtain ⟨i,hi⟩ := full p nh
      exact miss i hi
    · intro no p nh
      by_contra! miss
      exact no ⟨p,nh,miss⟩
  rw [cover, model, even_target dim ev, image_relations]
  push_neg
  constructor
  · rintro ⟨S,hr,hb,par⟩
    refine ⟨S, ?_,hr,hb⟩
    have cast_ne : (S.card : F) ≠ 0 := by simpa using par
    exact Nat.not_even_iff_odd.mp (fun x => cast_ne x.natCast_zmod_two)
  · rintro ⟨S,par,hr,hb⟩
    refine ⟨S,hr,hb,?_⟩
    have cast_ne : (S.card : F) ≠ 0 := fun eq =>
      (Nat.not_even_iff_odd.mpr par) (ZMod.natCast_eq_zero_iff_even.mp eq)
    simpa using cast_ne

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.even_target
#print axioms Green51EvenRelationCovers.even_coverage
