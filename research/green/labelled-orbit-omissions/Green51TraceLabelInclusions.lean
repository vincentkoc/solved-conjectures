import Green51EnumeratedLabelInclusions
import Green51SparseUniformPoissonLaw
import Green51UniformEmbeddingTransfer

/-! # Joint labelled survival probabilities by binary rank -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts
open scoped Classical BigOperators

namespace Green51LabelledOmissions

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem tuple_inclusion (D : Finset (K×K)) (w : F) (n r : ℕ) (x : Fin r → K×K)
    (inside : ∀ j,x j∈D) :
    inclusion (omitted (n:=n) D w) (tupleSet x)=passingMass x (fun _ => w) n := by
  classical
  have eqv (u : Fin n → K×K) :
      tupleSet x ⊆ omitted D w u ↔ ∀ i,u i∈passing x (fun _ => w) := by
    constructor
    · intro h i
      apply (passing_iff _ _ _).mpr
      intro j
      exact ((omitted_mem _ _ _ _).mp (h ((tuple_mem _ _).mpr ⟨j,rfl⟩))).2 i
    · intro h p hp
      obtain ⟨j,rfl⟩ := (tuple_mem _ _).mp hp
      exact (omitted_mem _ _ _ _).mpr ⟨inside j,fun i => (passing_iff _ _ _).mp (h i) j⟩
  have equal : sampleCount (fun u : Fin n → K×K => tupleSet x ⊆ omitted D w u) =
      (passing x (fun _ => w)).card^n := by
    rw [count_filter,←joint_histories x w n]
    apply congrArg Finset.card
    ext u
    simp only [mem_filter,mem_univ,true_and,eqv]
  rw [inclusion,event_card,equal]
  simp [passingMass,Fintype.card_fun,div_pow]

theorem tuple_discrepancy (x : Fin r → K×K) (w : F) (n : ℕ) :
    |passingMass x (fun _ => w) n-(rate n)^r| ≤ (rate n)^tupleRank x := by
  have le := passing_mass_bound x (fun _ => w) n
  have rk := rank_le_length x
  have nn : 0≤rate n := by unfold rate;positivity
  have cap : rate n≤1 := by
    unfold rate
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have drop := pow_le_pow_of_le_one nn cap rk
  rw [abs_le]
  constructor
  · have non : 0≤passingMass x (fun _ => w) n := by unfold passingMass;positivity
    linarith
  · change passingMass x _ n ≤ (rate n)^tupleRank x at le
    linarith [pow_nonneg nn r]

theorem rank_filter (D : Finset (K×K)) (nz : ∀ y∈D,y≠0) (r d : ℕ) :
    (distinctDraws D r).filter (fun x => tupleRank x=d)=distinctRows D r d := by
  classical
  ext x
  simp only [distinctRows,rankRows,mem_filter,distinct_draws_mem,draw_mem]
  constructor
  · rintro ⟨⟨ins,inj⟩,rk⟩
    exact ⟨⟨ins,rk⟩,inj,fun i => nz _ (ins i)⟩
  · rintro ⟨⟨ins,rk⟩,inj,_⟩
    exact ⟨⟨ins,inj⟩,rk⟩

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.tuple_inclusion
#print axioms Green51LabelledOmissions.tuple_discrepancy
#print axioms Green51LabelledOmissions.rank_filter
