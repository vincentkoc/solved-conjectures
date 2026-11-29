import Erdos722HalfTurnObstruction
import Erdos722ExactFreeCycles
import Erdos722FiveExactSpectrum

/-! The universal free-cycle packing property for five-point Steiner
pair designs has an eventual exact parity spectrum in the free order. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem cap_forbids_even_cycle {v n : ℕ} {D : DesignFamily v} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) (cap : PairCap D (univ \ U)) (two : 2≤n) (even : Even n) :
    ¬ExactFreeCycle D U n := by
  rintro ⟨e,_,intersect⟩
  obtain ⟨d,nz,_,B,hB,out,fixed⟩ := even_cap_fixed_block des U cap two even e
  have atZero : pointTurn U e 0=1 := by unfold pointTurn;rw [turn_zero,map_one]
  have zeroMem : B∈copyAt D U e 0 := mem_map.mpr ⟨B,hB,by
    change B.map (pointTurn U e 0).toEmbedding=B
    rw [atZero];exact map_refl⟩
  have dMem : B∈copyAt D U e d := mem_map.mpr ⟨B,hB,fixed⟩
  have both := mem_inter.mpr ⟨dMem,zeroMem⟩
  rw [intersect d 0 nz] at both
  exact out (mem_filter.mp both).2

theorem even_counterexample_in_design {v n : ℕ} {D : DesignFamily v} (des : D.IsBlockDesign 2 5)
    (two : 2≤n) (even : Even n) (room : n+5*n.choose 2<v) :
    ∃ U : Finset (Fin v),v-U.card=n ∧ ¬ExactFreeCycle D U n := by
  obtain ⟨C,size,cap⟩ := exists_pair_cap des n room
  let U := univ \ C
  have complement : univ \ U=C := by ext x;simp [U]
  have uc : U.card=v-n := by rw [show U=univ \ C from rfl,card_sdiff_of_subset (subset_univ C),
    card_univ,Fintype.card_fin,size]
  exact ⟨U,by omega,cap_forbids_even_cycle des U (complement.symm ▸ cap) two even⟩

theorem eventual_free_cycle_parity (n : ℕ) (large : 60≤n) :
    (∀ (v : ℕ) (D : Finset (Finset (Fin v))) (U : Finset (Fin v)),D.IsBlockDesign 2 5 →
      v-U.card=n → ExactFreeCycle D U n) ↔ Odd n := by
  constructor
  · intro all
    rcases Nat.even_or_odd n with even|odd
    · let v := 20*(n+5*n.choose 2+1)+1
      obtain ⟨D,des⟩ := (Five.Exact.five_spectrum v).mpr (Or.inr (Or.inl (by simp [v])))
      have room : n+5*n.choose 2<v := by dsimp [v];omega
      obtain ⟨U,count,fail⟩ := even_counterexample_in_design des (by omega : 2≤n) even room
      exact (fail (all v D U des count)).elim
    · exact odd
  · intro odd v D U des count
    rw [←count]
    exact odd_exact_free_cycle des U (by omega) (count.symm ▸ odd)

#print axioms cap_forbids_even_cycle
#print axioms even_counterexample_in_design
#print axioms eventual_free_cycle_parity
end
end Erdos722.CyclicPacking
