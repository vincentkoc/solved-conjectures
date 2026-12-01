import Green51VerticalTraceCost

/-! # the subcritical bound in odd degree when the power map is onto -/

open scoped Pointwise

open Finset Green51FibreBalance Green51EvenRelationCovers Green51RandomCubicWindow
open Green51PowerSubspaceCovers Green51PowerOrbitOptima
open scoped Classical

namespace Green51CriticalCubicParity

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem odd_bound {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m) (odd : Odd m)
    (z : I → K) (e : ℕ) (room : Fintype.card I < 2*m)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    ((allCovers z e).card:ℚ)/Fintype.card (I → Kˣ×K) ≤
      ((Fintype.card K:ℚ)-1)*(1/2:ℚ)^Fintype.card I := by
  classical
  let D := (univ : Finset K).erase 0
  let B := D.biUnion (fun y => event I (0,y) 0)
  have subset : (allCovers z e).map sampleCoordinates.toEmbedding ⊆ B := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
    have cover : Covers (fun i => ((w i).1:K)) (fun i => (w i).2) z e := (mem_filter.mp hw).2
    obtain ⟨y,ny,zero⟩ := odd_vertical hm dim odd _ _ z (fun i => (w i).1.ne_zero) e room full cover
    apply mem_biUnion.mpr
    refine ⟨y,mem_erase.mpr ⟨ny,mem_univ _⟩,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change traceValue (0,y) (sampleCoordinates w i)=0
    rw [normalized_trace]
    simpa using zero i
  have upper : (allCovers z e).card ≤ ∑ y∈D,(event I (0,y) 0).card := by
    exact (card_map ..) ▸ (card_le_card subset).trans (card_biUnion_le ..)
  let T : ℚ := Fintype.card (I → Kˣ×K)
  have den : 0<T := by dsimp [T];exact_mod_cast Fintype.card_pos
  have count : D.card=Fintype.card K-1 := by simp [D]
  calc _ ≤ (∑ y∈D,((event I (0,y) 0).card:ℚ))/T := by
           apply div_le_div_of_nonneg_right _ den.le
           exact_mod_cast upper
       _ = _ := Finset.sum_div ..
       _ ≤ ∑ _∈D,(1/2:ℚ)^Fintype.card I :=
           sum_le_sum fun y hy => vertical_rate I y (mem_erase.mp hy).1
       _ = _ := by simp [count,Nat.cast_sub (show 1 ≤ Fintype.card K by exact Fintype.card_pos)]

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.odd_bound
