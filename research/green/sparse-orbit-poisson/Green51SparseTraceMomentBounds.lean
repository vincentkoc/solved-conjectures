import Green51BinaryRankPartition
import Green51OmittedCellMoments

/-! # A finite comparison for all ordered omission moments -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def rate (n : ℕ) : ℝ := 1/(2:ℝ)^n

noncomputable def orderedMass (D : Finset (K×K)) (w : F) (n r : ℕ) : ℝ :=
  ∑ x∈distinctDraws D r,passingMass x (fun _ => w) n

noncomputable def rankMass (D : Finset (K×K)) (w : F) (n r d : ℕ) : ℝ :=
  ∑ x∈distinctRows D r d,passingMass x (fun _ => w) n

noncomputable def fullMass (D : Finset (K×K)) (n r : ℕ) : ℝ :=
  ((rankRows D r r).card:ℝ)*(rate n)^r

theorem mass_partition (D : Finset (K×K)) (nz : ∀ y∈D,y≠0) (w : F) (n r : ℕ) :
    orderedMass D w n r=∑ d∈range (r+1),rankMass D w n r d := by
  classical
  have sets (d : ℕ) :
      (distinctDraws D r).filter (fun x => tupleRank x=d)=distinctRows D r d := by
    ext x
    simp only [distinctRows,rankRows,mem_filter,distinct_draws_mem,draw_mem]
    constructor
    · rintro ⟨⟨inD,inj⟩,rk⟩
      exact ⟨⟨inD,rk⟩,inj,fun i => nz _ (inD i)⟩
    · rintro ⟨⟨inD,rk⟩,inj,_⟩
      exact ⟨⟨inD,inj⟩,rk⟩
  have forward : ∀ x∈distinctDraws D r,tupleRank x∈range (r+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (rank_le_length x))
  simpa only [sets,orderedMass,rankMass] using
    (sum_fiberwise_of_maps_to forward (fun x => passingMass x (fun _ => w) n)).symm

theorem full_mass (D : Finset (K×K)) (w : F) (n r : ℕ) : rankMass D w n r r=fullMass D n r := by
  classical
  have sets : distinctRows D r r=rankRows D r r := by
    ext x
    rw [distinct_row_mem]
    exact ⟨And.left,fun hx => ⟨hx,full_rank_distinct x ((rank_row_mem D x).mp hx).2⟩⟩
  rw [rankMass,sets,fullMass]
  calc
    _ = ∑ _∈rankRows D r r,(rate n)^r := by
      apply sum_congr rfl
      intro x hx
      exact passing_mass_full x _ n ((rank_row_mem D x).mp hx).2
    _ = _ := by simp

theorem rank_mass_bound (D : Finset (K×K)) (w : F) (n r d : ℕ) :
    rankMass D w n r d≤((distinctRows D r d).card:ℝ)*(rate n)^d := by
  calc
    _ ≤ ∑ _∈distinctRows D r d,(rate n)^d := by
      apply sum_le_sum
      intro x hx
      have rk : tupleRank x=d := ((rank_row_mem D x).mp ((distinct_row_mem D x).mp hx).1).2
      simpa only [rk,rate] using passing_mass_bound x (fun _ => w) n
    _ = _ := by simp

theorem moment_sandwich (D : Finset (K×K)) (nz : ∀ y∈D,y≠0) (w : F) (n r : ℕ)
    {ε : ℝ} (ep : 0≤ε) (pairs : ∀ a,((pairRows D a).card:ℝ)≤(D.card:ℝ)^2*ε) :
    fullMass D n r≤orderedMass D w n r ∧ orderedMass D w n r≤fullMass D n r+
      ∑ d∈range r,(patternCount r d:ℝ)*(D.card*rate n)^d*ε := by
  rw [mass_partition D nz,sum_range_succ,full_mass,add_comm]
  constructor
  · apply le_add_of_nonneg_right
    exact sum_nonneg (fun d _ => sum_nonneg (fun x _ => by unfold passingMass; positivity))
  · apply add_le_add_right
    apply sum_le_sum
    intro d hd
    have count := distinct_row_count D (mem_range.mp hd) ep pairs
    calc
      _ ≤ _ := rank_mass_bound D w n r d
      _ ≤ (Fintype.card (Fin r → Finset (Fin d))*((D.card:ℝ)^d*ε))*(rate n)^d :=
        mul_le_mul_of_nonneg_right count (by unfold rate; positivity)
      _ = _ := by unfold patternCount; rw [mul_pow]; ring

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.rate
#print axioms Green51SparseOrbitCounts.orderedMass
#print axioms Green51SparseOrbitCounts.rankMass
#print axioms Green51SparseOrbitCounts.fullMass
#print axioms Green51SparseOrbitCounts.mass_partition
#print axioms Green51SparseOrbitCounts.full_mass
#print axioms Green51SparseOrbitCounts.rank_mass_bound
#print axioms Green51SparseOrbitCounts.moment_sandwich
