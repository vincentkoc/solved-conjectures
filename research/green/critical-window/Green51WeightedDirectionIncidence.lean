import Green51BernoulliDirectionMoments
import Green51TypicalSingleDirection

/-! # Binomial moments counted by row or by missing direction sets -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51DirectionCounts Green51BoundaryPairs Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def pointMass (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (b : ℕ) (p : ℝ) := mass p (univ.filter fun B : Finset V => (missing B).card=b)

theorem moment_by_row (p : ℝ) (j : ℕ) :
    moment V j p=∑ B : Finset V,rowWeight p B*((missing B).card.choose j : ℝ) := by
  classical
  have masks (B : Finset V) : ((dirs V).powersetCard j).filter
      (fun S => ∀ u∈S,u∉B+B) = (missing B).powersetCard j := by
    ext S
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨sub,c⟩,all⟩
      exact ⟨fun u hu => (mem_missing B u).2 ⟨(mem_erase.mp (sub hu)).1,all u hu⟩,c⟩
    · rintro ⟨sub,c⟩
      exact ⟨⟨fun u hu => mem_erase.mpr ⟨((mem_missing B u).1 (sub hu)).1,mem_univ _⟩,c⟩,
        fun u hu => ((mem_missing B u).1 (sub hu)).2⟩
  unfold moment survival mass
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [←sum_filter,masks]
  simp [mul_comm]

theorem point_by_row (p : ℝ) (b : ℕ) :
    pointMass V b p=∑ B : Finset V, rowWeight p B * (if (missing B).card=b then 1 else 0) := by
  classical
  unfold pointMass mass
  rw [sum_filter]
  apply sum_congr rfl
  intro B _
  split_ifs <;> simp

end Green51PoissonRows

#print axioms Green51PoissonRows.pointMass
#print axioms Green51PoissonRows.moment_by_row
#print axioms Green51PoissonRows.point_by_row
