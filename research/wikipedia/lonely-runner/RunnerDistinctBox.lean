import RunnerNearMissCount

/-! Removing repeated speeds costs at most a constant times the boundary of the speed box. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset

theorem box_card (k N : ℕ) : (box k N).card=N^k := by simp [box,Fintype.card_piFinset]

noncomputable def collision {k : ℕ} (N : ℕ) (i j : Fin (k+1)) :
    Finset (Fin (k+1) → ℕ) := by
  classical
  exact (box (k+1) N).filter (fun v => i≠j ∧ v i=v j)

theorem collision_card {k N : ℕ} (i j : Fin (k+1)) : (collision N i j).card≤N^k := by
  classical
  rw [← box_card k N]
  apply card_le_card_of_injOn (fun v => fun t => v (i.succAbove t))
  · intro v hv
    obtain ⟨hb,_⟩ := mem_filter.mp (show v∈(box (k+1) N).filter _ from hv)
    exact Fintype.mem_piFinset.mpr (fun t => Fintype.mem_piFinset.mp hb (i.succAbove t))
  · intro v hv w hw he
    obtain ⟨_,hne,hv'⟩ := mem_filter.mp (show v∈(box (k+1) N).filter _ from hv)
    obtain ⟨_,_,hw'⟩ := mem_filter.mp (show w∈(box (k+1) N).filter _ from hw)
    have hj : ∃ t, j=i.succAbove t := (Fin.eq_self_or_eq_succAbove i j).resolve_left hne.symm
    obtain ⟨b,hb⟩ := hj
    funext x
    rcases Fin.eq_self_or_eq_succAbove i x with rfl|⟨u,rfl⟩
    · exact hv'.trans ((by simpa only [hb] using congrFun he b : v j=w j).trans hw'.symm)
    · exact congrFun he u

theorem repeated_card {k N : ℕ} :
    ((box (k+1) N).filter (fun v => ¬Function.Injective v)).card ≤ (k+1)^2*N^k := by
  classical
  have sub : (box (k+1) N).filter (fun v => ¬Function.Injective v) ⊆
      univ.biUnion (fun i => univ.biUnion (fun j => collision N i j)) := by
    intro v hv
    obtain ⟨hb,hn⟩ := mem_filter.mp hv
    simp only [Function.Injective,not_forall] at hn
    obtain ⟨i,j,he,hne⟩ := hn
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_filter.mpr ⟨hb,hne,he⟩⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ i : Fin (k+1), (univ.biUnion (fun j => collision N i j)).card := card_biUnion_le
    _ ≤ ∑ _i : Fin (k+1), (k+1)*N^k := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j : Fin (k+1), (collision N i j).card := card_biUnion_le
        _ ≤ ∑ _j : Fin (k+1), N^k := sum_le_sum fun j _ => collision_card i j
        _ = _ := by simp
    _ = _ := by simp [pow_two,Nat.mul_assoc]

noncomputable def distinctPart {k : ℕ} (s : Finset (Fin k → ℕ)) : Finset (Fin k → ℕ) := by
  classical
  exact s.filter Function.Injective

theorem distinct_loss {k N : ℕ} {s : Finset (Fin (k+1) → ℕ)} (hs : s⊆box (k+1) N) :
    s.card ≤ (distinctPart s).card+(k+1)^2*N^k := by
  classical
  have hsub : s.filter (fun v => ¬Function.Injective v) ⊆
      (box (k+1) N).filter (fun v => ¬Function.Injective v) := by
    intro v hv
    exact mem_filter.mpr ⟨hs (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
  have hcard := (card_le_card hsub).trans repeated_card
  have hsplit := card_filter_add_card_filter_not (s:=s) (p:=Function.Injective)
  change s.card≤(s.filter Function.Injective).card+_
  omega

#print axioms LonelyRunnerConjecture.HalfScale.repeated_card
#print axioms LonelyRunnerConjecture.HalfScale.distinct_loss

end LonelyRunnerConjecture.HalfScale
