import Green51ReplicationOfTypes
import Green51SubgroupTypeExponent
import Green51PairedOccupancyCost

/-! # Sharp exponents for exact translate representation histograms -/

open scoped Pointwise

open Finset Real Filter Green51ExactTilingMenus
namespace Green51OccupancyTypes
open scoped Classical Pointwise Topology

/-- The exponential cost for a prescribed integral mean-one profile is universal and is
attained on product subgroups at every sufficiently large compatible sample size. -/
theorem original {d : ℕ} (w : Fin (d+1) → ℕ) (wp : 0<total_mass w)
    (mean : (∑ j,w j*j.val)=total_mass w) {ε : ℝ} (ep : 0<ε) :
    let μ := proportions w (total_mass w)
    let D := poisson_cost (range (d+1)) μ
    ∃ N : ℕ,
      (∀ {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G] (A : Finset G) (b : ℕ),
        N≤A.card → N≤b → Fintype.card G=b*A.card → type_fraction A b μ≤exp (b*(-D+ε))) ∧
      (∀ (H K : Type*) [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] [AddGroup H] [AddGroup K],
        N≤Fintype.card H → N≤Fintype.card K → total_mass w ∣ Fintype.card K →
        exp (Fintype.card K*(-D-ε))≤type_fraction (product_tile H K) (Fintype.card K) μ) := by
  let μ := proportions w (total_mass w)
  obtain ⟨nn,off,total⟩ := finite_law w wp
  obtain ⟨u,hu⟩ := universal_poisson_upper (range (d+1)) μ nn off total ep
  obtain ⟨l,hl⟩ := product_poisson_lower (range (d+1)) μ off ep
  refine ⟨max d (max u l),?_,?_⟩
  · intro G _ _ _ A b ha hb order
    exact hu A b (by omega) (by omega) order
  · intro H K _ _ _ _ _ _ ha hb divides
    obtain ⟨m,sum,weighted,model⟩ := repeated_type w (show d≤Fintype.card H by omega) Fintype.card_pos wp mean divides
    exact hl H K (by omega) (by omega) m sum weighted model

theorem paired_threshold {ε : ℝ} (ep : 0<ε) :
    let μ := proportions paired 2
    ∃ N : ℕ,
      (∀ {G : Type*} [Fintype G] [AddGroup G] [DecidableEq G] (A : Finset G) (b : ℕ),
        N≤A.card → N≤b → Fintype.card G=b*A.card → type_fraction A b μ≤exp (b*(-(1-log 2/2)+ε))) ∧
      (∀ (H K : Type*) [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] [AddGroup H] [AddGroup K],
        N≤Fintype.card H → N≤Fintype.card K → 2 ∣ Fintype.card K →
        exp (Fintype.card K*(-(1-log 2/2)-ε))≤type_fraction (product_tile H K) (Fintype.card K) μ) := by
  have h := original paired (show 0<total_mass paired by decide) paired_mean ep
  dsimp only at h
  rw [paired_cost,total_paired] at h
  exact h

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.original
#print axioms Green51OccupancyTypes.paired_threshold
