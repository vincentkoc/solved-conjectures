import Green51SixteenOrbits
import Green51SystematicChecks
import Green51RankMultiplicity

/-! # Representatives of the five affine ranks on sixteen labels -/

open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51PairedTypes Green51SystematicChecks
open scoped Classical Pointwise
namespace Green51SixteenModels
local notation "F" => ZMod 2

private def units (n : ℕ) := 0 :: (List.range n).map (fun j => 2^j)
private def extra : Fin 5 → List ℕ :=
  ![[685,822,967,1016,603],[685,1265,1016,603],[3676,1016,603],[1016,7175],[16383]]

def model (k : Fin 5) : Finset (Cube (10+k.val)) :=
  rows (10+k.val) (units (10+k.val)) ∪ rows (10+k.val) (extra k)

private theorem checks : ∀ k : Fin 5,
    (model k).card = 16 ∧ (∑ x ∈ model k, x) = 0 ∧
    (units (10+k.val)).all (fun v => decide ((supp (point (10+k.val) v)).card ≤ 1)) = true ∧
    test (10+k.val) 0 0 (extra k) = true ∧ (0 : Cube (10+k.val)) ∈ model k ∧
    ∀ i : Fin (10+k.val), Pi.single i (1:F) ∈ model k := by
  decide +kernel

theorem representatives (k : Fin 5) : (model k).card = 16 ∧ (∑ x ∈ model k, x) = 0 ∧
    ¬FlatAt (model k) 0 ∧ Module.finrank F (directions (model k)) = 10+k.val := by
  obtain ⟨cnt,sum,light,tested,zero,coordinates⟩ := checks k
  refine ⟨cnt,sum,?_,?_⟩
  · intro flat
    obtain ⟨T,sub,sz,z⟩ := (Green51SparseDimensions.linear_three_iff (model k) (by omega)).mp ((flat_zero _).mp flat)
    exact no_short_sum _ _ _ light tested T sub sz z
  · have u (i : Fin (10+k.val)) : Pi.single i (1:F) ∈ directions (model k) := by
      apply Submodule.subset_span
      change Pi.single i (1:F) ∈ model k + model k
      simpa only [add_zero] using add_mem_add (coordinates i) zero
    have full : directions (model k) = ⊤ := by
      apply top_unique
      rw [←(Pi.basisFun F (Fin (10+k.val))).span_eq]
      exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;rw [Pi.basisFun_apply];exact u i)
    rw [full,finrank_top]
    simp [Cube]

/-- The affine rank of a sixteen-label zero sum without a linear three-space
in the double can be any integer from ten through fourteen that fits in the ambient space. -/
theorem spectrum (n d : ℕ) :
    (∃ A : Finset (Cube n), A.card = 16 ∧ (∑ x ∈ A, x) = 0 ∧
      ¬FlatAt A 0 ∧ Module.finrank F (directions A) = d) ↔
      10 ≤ d ∧ d ≤ 14 ∧ d ≤ n := by
  constructor
  · rintro ⟨A,card,sum,avoid,rfl⟩
    obtain ⟨lo,hi⟩ := Green51SixteenOrbits.rank_bounds A card sum avoid
    exact ⟨lo,hi,by simpa [Cube] using Submodule.finrank_le (directions A)⟩
  · rintro ⟨lo,hi,fits⟩
    let k : Fin 5 := ⟨d-10,by omega⟩
    have level : 10 + k.val = d := by dsimp only [k]; omega
    have enough : Module.finrank F (Cube (10+k.val)) ≤ Module.finrank F (Cube n) := by
      simpa [Cube,level] using fits
    obtain ⟨f,inj⟩ := finrank_le_iff_exists_linearMap.mp enough
    obtain ⟨card,sum,avoid,rank⟩ := representatives k
    let A := model k
    refine ⟨A.image f,(card_image_of_injective _ inj).trans card,?_,?_,?_⟩
    · rw [sum_image (fun _ _ _ _ eq => inj eq)]
      rw [←map_sum]
      exact sum ▸ f.map_zero
    · intro h
      exact avoid ((Green51TenDimensions.flat_image f inj A 0).mp (by simpa only [map_zero] using h))
    · have copy : AffineCopy A (A.image f) := ⟨f,0,inj,by simp only [zero_add]⟩
      exact (copy_rank copy).trans (rank.trans level)

/-- The ranks in the spectrum distinguish exactly the affine equivalence classes. -/
theorem orbit_iff {n : ℕ} (A B : Finset (Cube n)) (ac : A.card = 16) (bc : B.card = 16)
    (az : (∑ x ∈ A, x) = 0) (bz : (∑ x ∈ B, x) = 0)
    (af : ¬FlatAt A 0) (bf : ¬FlatAt B 0) :
    (∃ (g : Cube n ≃ₗ[F] Cube n) (t : Cube n), A.image (fun x => g x+t) = B) ↔
      Module.finrank F (directions A) = Module.finrank F (directions B) := by
  constructor
  · rintro ⟨g,t,h⟩
    have copy : AffineCopy A B := ⟨g.toLinearMap,t,g.injective,by simpa only [LinearEquiv.coe_coe,add_comm t] using h⟩
    exact (copy_rank copy).symm
  · exact Green51SixteenOrbits.of_equal_rank A B ac bc az bz af bf

/-- Sixteen-point zero sums whose double avoids three-spaces through zero. -/
abbrev Config (n : ℕ) := {A : Finset (Cube n) //
  A.card = 16 ∧ (∑ x ∈ A, x) = 0 ∧ ¬FlatAt A 0}

def orbits (n : ℕ) : Setoid (Config n) where
  r A B := ∃ (g : Cube n ≃ₗ[F] Cube n) (t : Cube n), A.val.image (fun x => g x+t) = B.val
  iseqv := by
    have iffRank (A B : Config n) := orbit_iff A.val B.val A.property.1 B.property.1
      A.property.2.1 B.property.2.1 A.property.2.2 B.property.2.2
    exact ⟨fun A => (iffRank A A).mpr rfl,
      fun {A B} h => (iffRank B A).mpr ((iffRank A B).mp h).symm,
      fun {A B C} h k => (iffRank A C).mpr (((iffRank A B).mp h).trans ((iffRank B C).mp k))⟩

/-- The ambient affine orbits are indexed by all the integers in the indicated interval. -/
noncomputable def rankEquiv (n : ℕ) : Quotient (orbits n) ≃ ↥(Icc 10 (min n 14)) := by
  classical
  let R (A : Config n) := Module.finrank F (directions A.val)
  have inside (A : Config n) : R A ∈ Icc 10 (min n 14) := by
    have h := (spectrum n (R A)).mp ⟨A.val,A.property.1,A.property.2.1,A.property.2.2,rfl⟩
    exact mem_Icc.mpr ⟨h.1,le_min h.2.2 h.2.1⟩
  have iffRank (A B : Config n) := orbit_iff A.val B.val A.property.1 B.property.1
    A.property.2.1 B.property.2.1 A.property.2.2 B.property.2.2
  let map : Quotient (orbits n) → ↥(Icc 10 (min n 14)) :=
    Quotient.lift (fun A => ⟨R A,inside A⟩) (fun A B h => Subtype.ext ((iffRank A B).mp h))
  apply Equiv.ofBijective map
  constructor
  · intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro A B eq
    exact Quotient.sound ((iffRank A B).mpr (congrArg Subtype.val eq))
  · rintro ⟨d,hd⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp hd
    obtain ⟨A,size,sum,avoid,rank⟩ := (spectrum n d).mpr ⟨lo,(le_min_iff.mp hi).2,(le_min_iff.mp hi).1⟩
    exact ⟨Quotient.mk _ ⟨A,size,sum,avoid⟩,Subtype.ext rank⟩

theorem count_orbits (n : ℕ) : Nat.card (Quotient (orbits n)) = min n 14 + 1 - 10 := by
  rw [Nat.card_congr (rankEquiv n),Nat.card_eq_fintype_card,Fintype.card_coe,Nat.card_Icc]

/-- Incidence is constant on each of the five classes. -/
theorem flat_count {n : ℕ} (A : Config n) : (Green51WitnessIncidence.family A.val).ncard =
    if Module.finrank F (directions A.val) = 10 then 15
    else if Module.finrank F (directions A.val) = 11 then 1 else 0 := by
  classical
  have only : Green51RankMultiplicity.sixteenRelations A.val = {A.val} := by
    ext T
    simp only [Green51RankMultiplicity.sixteenRelations,mem_filter,mem_powersetCard,mem_singleton]
    constructor
    · rintro ⟨⟨sub,size⟩,_⟩
      exact eq_of_subset_of_card_le sub (le_of_eq (A.property.1.trans size.symm))
    · rintro rfl
      exact ⟨⟨Subset.rfl,A.property.1⟩,A.property.2.1⟩
  rw [Green51RankMultiplicity.multiplicity A.val A.property.2.2,only,sum_singleton]

theorem avoids_iff {n : ℕ} (A : Config n) : (¬∃ p, FlatAt A.val p) ↔
    12 ≤ Module.finrank F (directions A.val) := by
  constructor
  · intro none
    by_contra! low
    exact none (Green51AffineRankTest.of_sixteen A.val A.property.1 A.property.2.1 (by omega))
  · rintro high hit
    have cases := Green51WitnessIncidence.exact_count A.val ⟨A.property.1,A.property.2.2,hit⟩
    omega

end Green51SixteenModels
#print axioms Green51SixteenModels.representatives
#print axioms Green51SixteenModels.spectrum
#print axioms Green51SixteenModels.orbit_iff
#print axioms Green51SixteenModels.rankEquiv
#print axioms Green51SixteenModels.count_orbits
#print axioms Green51SixteenModels.flat_count
#print axioms Green51SixteenModels.avoids_iff
