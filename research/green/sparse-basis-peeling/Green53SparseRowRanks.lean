import Green53SparseFrameWeights

/-! # Rows supported on a restricted coordinate domain -/

open scoped Pointwise

namespace Green53ThinBasisPeeling
open Finset Green53SparseFrameReadings
open scoped Classical
variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]

noncomputable def internalRows (S : E → Finset J) (U : Finset J) : Finset E :=
  univ.filter fun e => S e ⊆ U

/-- Restricting the input to U still realizes every output assignment on rows
supported in U. Thus any one basis has at most |U| such rows. -/
theorem internal_rank (b : (J → F) ≃ₗ[F] (J → F)) (U : Finset J) :
    (internalRows (rowSupport b) U).card ≤ U.card := by
  classical
  let V := internalRows (rowSupport b) U
  let f (u : U → F) (j : V) := b (patch U 0 u) j.val
  have surj : Function.Surjective f := by
    intro z
    let y := patch V 0 z
    let x := b.symm y
    refine ⟨fun h => x h.val,?_⟩
    funext j
    have same : b (patch U 0 (fun h => x h.val)) j.val=b x j.val := by
      rw [row_evaluation b _ j.val,row_evaluation b x j.val]
      apply sum_congr rfl
      intro h hh
      have inside : h∈U := (mem_filter.mp j.property).2 hh
      simp [patch,inside]
    change b (patch U 0 (fun h => x h.val)) j.val=z j
    rw [same]
    simp [x,y,patch,j.property]
  have bound := Fintype.card_le_of_surjective f surj
  simp only [Fintype.card_fun,Fintype.card_coe,show Fintype.card F=2 by decide] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound

theorem internal_frame_rank (b : I → (J → F) ≃ₗ[F] (J → F)) (U : Finset J) :
    (internalRows (frameSupport b) U).card ≤ Fintype.card I*U.card := by
  classical
  let f (e:I×J) : Σ _ : I,J := ⟨e.1,e.2⟩
  have rows : (internalRows (frameSupport b) U).card ≤ (univ.sigma fun i => internalRows (rowSupport (b i)) U).card := by
    apply card_le_card_of_injOn f
    · intro e he
      exact mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩⟩
    · intro p _ q _ eq
      exact congrArg (fun z : Σ _ : I,J => (z.1,z.2)) eq
  rw [card_sigma] at rows
  apply rows.trans
  exact (sum_le_sum (fun i _ => internal_rank (b i) U)).trans_eq (by simp)
end Green53ThinBasisPeeling

#print axioms Green53ThinBasisPeeling.internalRows
#print axioms Green53ThinBasisPeeling.internal_rank
#print axioms Green53ThinBasisPeeling.internal_frame_rank
