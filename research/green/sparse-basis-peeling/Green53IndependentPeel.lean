import Green53PeelingIncidences
import Green53CoordinateColouring

/-! # Simultaneous removal of light, noninteracting inputs -/

open scoped Pointwise

namespace Green53ThinBasisPeeling
open Finset Green53SparseFrameReadings
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J]

/-- At least a fixed fraction of the remaining inputs can be removed together.
No remaining character meets two removed inputs; each removed input owns only
boundedly many remaining characters. -/
theorem independent_peel (S : E → Finset J) (U : Finset J) (B K : ℕ)
    (width : ∀ e, (S e).card ≤ B) (mass : (internalRows S U).card ≤ K*U.card) :
    ∃ Y : Finset J, Y⊆U ∧ U.card ≤ (2*(2*(B*K)*B+1))*Y.card ∧
      (∀ j∈Y, (localEdges S U j).card ≤ 2*(B*K)) ∧
      ∀ e∈internalRows S U, ∀ j∈Y, j∈S e → ∀ h∈Y, h∈S e → h=j := by
  classical
  let M := B*K
  let G := light S U M
  let N (j:J) := if j∈G then G ∩ (localEdges S U j).biUnion S else ∅
  have deg (j:J) : (N j).card ≤ (2*M)*B := by
    by_cases hj : j∈G
    · have cnt := (mem_filter.mp hj).2
      calc
        _ ≤ ((localEdges S U j).biUnion S).card := by simp [N,hj,card_le_card inter_subset_right]
        _ ≤ ∑ e∈localEdges S U j,(S e).card := card_biUnion_le
        _ ≤ ∑ _e∈localEdges S U j,B := sum_le_sum fun e _ => width e
        _ = (localEdges S U j).card*B := by simp
        _ ≤ _ := Nat.mul_le_mul_right B cnt
    · simp [N,hj]
  have symm (j h:J) (hh : h∈N j) : j∈N h := by
    by_cases hj : j∈G
    · rw [show N j=G ∩ (localEdges S U j).biUnion S from if_pos hj] at hh
      obtain ⟨hg,inc⟩ := mem_inter.mp hh
      obtain ⟨e,ej,eh⟩ := mem_biUnion.mp inc
      rw [show N h=G ∩ (localEdges S U h).biUnion S from if_pos hg]
      exact mem_inter.mpr ⟨hj,mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp ej).1,eh⟩,(mem_filter.mp ej).2⟩⟩
    · simp [N,hj] at hh
  obtain ⟨col,small,proper⟩ := colour_neighbourhoods N _ deg symm
  let L := (2*M)*B+1
  let cells (l:ℕ) := G.filter fun j => col j=l
  obtain ⟨l,_,large⟩ := exists_max_image (range L) (fun z => (cells z).card) (by simp [L])
  have cover : G.card≤L*(cells l).card := by
    calc
      _ = ∑ z∈range L,(cells z).card := card_eq_sum_card_fiberwise fun j _ => mem_range.mpr (small j)
      _ ≤ ∑ _z∈range L,(cells l).card := sum_le_sum fun z hz => large z hz
      _ = _ := by simp
  have mid := half_light S U M (incidence_budget S U B K width mass)
  have inside (j:J) (hj : j∈cells l) : j∈G := (mem_filter.mp hj).1
  refine ⟨cells l,fun j hj => (mem_filter.mp (inside j hj)).1,?_,fun j hj => (mem_filter.mp (inside j hj)).2,?_⟩
  · exact mid.trans ((Nat.mul_le_mul_left 2 cover).trans_eq (by simp [L,M,Nat.mul_assoc]))
  · intro e he j hj ej h hh eh
    by_contra ne
    have hn : h∈N j := by
      rw [show N j=G ∩ (localEdges S U j).biUnion S from if_pos (inside j hj)]
      exact mem_inter.mpr ⟨inside h hh,mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,ej⟩,eh⟩⟩
    exact proper j h ne hn ((mem_filter.mp hh).2.trans (mem_filter.mp hj).2.symm)
end Green53ThinBasisPeeling

#print axioms Green53ThinBasisPeeling.independent_peel
