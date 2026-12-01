import Green51CubicAffineTraceFibre
import Green51EvenCubicRareCoverLaw

/-! # a lower bound from odd coefficient relations at every dimension -/

open scoped Pointwise

open Finset Green51FibreBalance Green51EvenRelationCovers Green51PowerSubspaceCovers
open scoped Classical

namespace Green51CriticalCubicParity

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem from_relation {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m) (ev : Even m)
    (z : I → K) (e : ℕ) (w : I → Kˣ×K) (rel : sampleCoordinates w ∈ relationUnion I K) :
    w ∈ allCovers z e := by
  obtain ⟨S,hs,wit⟩ := mem_biUnion.mp rel
  have odd : Odd S.card := (mem_filter.mp (mem_filter.mp hs).1).2
  have eq := (mem_relation S _).mp wit
  rw [sampled_sum] at eq
  exact mem_filter.mpr ⟨mem_univ _,even_sufficient hm dim ev _ _ z (fun i => (w i).1.ne_zero)
    e S odd (congrArg Prod.fst eq) (congrArg Prod.snd eq)⟩

theorem even_count {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m) (ev : Even m)
    (z : I → K) (e : ℕ) (i : I) :
    let L := 2^(Fintype.card I-1)-Fintype.card I
    let A := Fintype.card (Kˣ×K)
    L*((A-Fintype.card K)*A^(Fintype.card I-2)) ≤
      (allCovers z e).card+L.choose 2*A^(Fintype.card I-2) := by
  have sub : (relationUnion I K).map sampleCoordinates.symm.toEmbedding ⊆ allCovers z e := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
    apply from_relation hm dim ev
    simpa using hw
  have le : (relationUnion I K).card ≤ (allCovers z e).card := by
    simpa only [card_map] using card_le_card sub
  exact (union_size (K := K) i).2.trans (Nat.add_le_add_right le _)

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.from_relation
#print axioms Green51CriticalCubicParity.even_count
