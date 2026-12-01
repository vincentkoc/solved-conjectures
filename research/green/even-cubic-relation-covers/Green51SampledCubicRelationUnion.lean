import Green51OddWitnessUnionSize
import Green51EvenTripleCoverProbability

/-! # the union of normalized relations counts the original graph families -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

noncomputable def sampleCoordinates :
    (I → Kˣ×K) ≃ (I → Kˣ×K) := Equiv.piCongrRight fun _ => shearCoordinates

noncomputable def allCovers (z : I → K) (e : ℕ) : Finset (I → Kˣ×K) :=
  univ.filter fun w => Covers (fun i => ((w i).1:K)) (fun i => (w i).2) z e

theorem sampled_sum (w : I → Kˣ×K) (S : Finset I) :
    (∑ j ∈ S, rowVector (sampleCoordinates w j)) =
      ((∑ j ∈ S, (((w j).1:K))⁻¹), ∑ j ∈ S, (w j).2/((w j).1:K)) := by
  apply Prod.ext
  · change (AddMonoidHom.fst K K) (∑ j ∈ S, rowVector (sampleCoordinates w j)) = _
    rw [map_sum]
    simp [rowVector,sampleCoordinates,shearCoordinates,Equiv.piCongrRight]
  · change (AddMonoidHom.snd K K) (∑ j ∈ S, rowVector (sampleCoordinates w j)) = _
    rw [map_sum]
    rfl

theorem sample_cover_iff {m : ℕ} (dim : Module.finrank F K = m) (ev : Even m)
    (z : I → K) (e : ℕ) (room : 2*(Fintype.card I+3)+6*Nat.sqrt m ≤ m) (w : I → Kˣ×K) :
    w ∈ allCovers z e ↔ sampleCoordinates w ∈ relationUnion I K := by
  classical
  let u := fun i => ((w i).1:K)
  let b := fun i => (w i).2
  have rl : Module.finrank F (modelMap u b).range ≤ Fintype.card I := by
    simpa using (Submodule.finrank_le (modelMap u b).range)
  have test := even_coverage dim ev u b z (fun i => (w i).1.ne_zero) e (by omega)
  change w ∈ univ.filter (fun v : I → Kˣ×K => Covers (fun i => ((v i).1:K)) (fun i => (v i).2) z e) ↔ _
  rw [mem_filter]
  simp only [mem_univ,true_and,relationUnion,mem_biUnion]
  change Covers u b z e ↔ _
  rw [test]
  constructor
  · rintro ⟨S,odd,hr,hb⟩
    have large : 2 ≤ S.card := by
      by_contra! small
      obtain ⟨a,ha⟩ := odd
      have one : S.card = 1 := by omega
      obtain ⟨i,rfl⟩ := card_eq_one.mp one
      have bad : (u i)⁻¹ = 0 := by simpa using hr
      exact (inv_ne_zero (w i).1.ne_zero) bad
    have mem : S ∈ candidates I := by simp [candidates,oddSupports,odd,large]
    refine ⟨S,mem,(mem_relation S _).mpr ?_⟩
    rw [sampled_sum]
    exact Prod.ext hr hb
  · rintro ⟨S,hs,wit⟩
    have odd : Odd S.card := (mem_filter.mp (mem_filter.mp hs).1).2
    have eq := (mem_relation S _).mp wit
    rw [sampled_sum] at eq
    exact ⟨S,odd,congrArg (Prod.fst : K×K → K) eq,congrArg (Prod.snd : K×K → K) eq⟩

theorem physical_count {m : ℕ} (dim : Module.finrank F K = m) (ev : Even m)
    (z : I → K) (e : ℕ) (room : 2*(Fintype.card I+3)+6*Nat.sqrt m ≤ m) :
    (allCovers z e).card = (relationUnion I K).card := by
  classical
  apply card_bij (fun x _ => sampleCoordinates x)
  · exact fun w hw => (sample_cover_iff dim ev z e room w).mp hw
  · exact fun _ _ _ _ eq => sampleCoordinates.injective eq
  · intro x hx
    refine ⟨sampleCoordinates.symm x, ?_,sampleCoordinates.apply_symm_apply x⟩
    apply (sample_cover_iff dim ev z e room _).mpr
    simpa using hx

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.sampled_sum
#print axioms Green51EvenRelationCovers.sample_cover_iff
#print axioms Green51EvenRelationCovers.physical_count
