import Green51CubicPairShearRanks
import Green51BinaryRankTriangleRealization

/-! # realizing each feasible triple with actual cubic shears -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51TripleCubicSpectra

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def threeShears (f g : K →ₗ[F] K) : K →ₗ[F] (Fin 3 → K) :=
  LinearMap.pi ![0,f,g]

theorem shear_ranks (f g : K →ₗ[F] K) :
    PairRanks (threeShears f g) (rankOf f) (rankOf g) (rankOf (f+g)) := by
  have h01 : differenceMap (threeShears f g) 0 1=f := by ext x; simp [differenceMap,threeShears]
  have h02 : differenceMap (threeShears f g) 0 2=g := by ext x; simp [differenceMap,threeShears]
  have h12 := third_difference (threeShears f g)
  rw [h01,h02] at h12
  exact ⟨congrArg rankOf h01,congrArg rankOf h02,congrArg rankOf h12.symm⟩

theorem rank_triples_iff {a b c : ℕ} (large : (a+b+c+1)/2 ≤ Module.finrank F K) :
    (∃ L : K →ₗ[F] (Fin 3 → K),PairRanks L a b c) ↔ Triangle a b c := by
  constructor
  · rintro ⟨L,rank⟩
    exact (finite_spectrum K large).mp (pair_ranks_fit L rank)
  · intro h
    obtain ⟨f,g,ha,hb,hc⟩ := realize_ranks K h large
    exact ⟨threeShears f g,by simpa only [←ha,←hb,←hc] using shear_ranks f g⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.shear_ranks
#print axioms Green51TripleCubicSpectra.rank_triples_iff
