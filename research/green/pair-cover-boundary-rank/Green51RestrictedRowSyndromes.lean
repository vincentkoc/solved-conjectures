import Green51OddBoundaryWords
import Green51TwoBitExpansion

/-! # Reading binary words from a subfamily of circuit rows -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51CircuitMatching Green51SixBlocks
open scoped BigOperators symmDiff
namespace Green51BoundaryRank

variable {α β κ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq κ]

def restricted (W S : Finset α) : Finset (↑W : Type _) := univ.filter (fun i => i.val∈S)

theorem restricted_delta (W S T : Finset α) : restricted W (S ∆ T)=restricted W S ∆ restricted W T := by
  ext i
  by_cases a : i.val∈S <;> by_cases b : i.val∈T <;> simp [restricted,mem_symmDiff,a,b]

noncomputable def numbered (Z : Finset β) : Fin Z.card ≃ (↑Z : Type _) :=
  (Z.equivFinOfCardEq (rfl : Z.card=Z.card)).symm

noncomputable def coded (Z S : Finset β) : Word Z.card := fun i =>
  if (numbered Z i).val∈S then 1 else 0

theorem coded_delta (Z S T : Finset β) : coded Z (S ∆ T)=coded Z S+coded Z T := by
  funext i
  by_cases a : (numbered Z i).val∈S <;> by_cases b : (numbered Z i).val∈T <;>
    simp [coded,mem_symmDiff,a,b,ZModModule.add_self]

theorem present (W : Finset α) (Z : Finset β) (S : κ → Finset α) (A : κ → Finset β)
    (Q : (↑W : Type _) → (↑W : Type _) → Word Z.card)
    (edge : ∀ i j,i≠j → ∃ u,restricted W (S u)={i,j} ∧ coded Z (A u)=Q i j)
    {Y v k} (word : Reaches Q Y v k) :
    ∃ X : Finset κ,X.card≤ k ∧ restricted W (bits S X)=Y ∧ coded Z (bits A X)=v := by
  classical
  induction word with
  | nil => exact ⟨∅,by simp,by simp [bits,restricted],by ext i;simp [bits,coded]⟩
  | edge i j ij =>
    obtain ⟨u,sv,av⟩ := edge i j ij
    exact ⟨{u},by simp,by simpa [bits,symmDiff] using sv,by simpa [bits,symmDiff] using av⟩
  | combine x y hx hy =>
    obtain ⟨I,ic,is,ia⟩ := hx
    obtain ⟨J,jc,js,ja⟩ := hy
    have cnt := (card_le_card (show I ∆ J⊆I∪J from symmDiff_subset_union)).trans (card_union_le I J)
    exact ⟨I ∆ J,by omega,by rw [bits_delta,restricted_delta,is,js],by rw [bits_delta,coded_delta,ia,ja]⟩
  | weaken x bound ih =>
    obtain ⟨J,c,s,a⟩ := ih
    exact ⟨J,c.trans bound,s,a⟩

end Green51BoundaryRank

#print axioms Green51BoundaryRank.restricted_delta
#print axioms Green51BoundaryRank.coded_delta
#print axioms Green51BoundaryRank.present
