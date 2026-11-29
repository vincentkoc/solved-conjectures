import Green51ElevenExtensionSums
import Green51ElevenThresholds

/-! # Extending small binary configurations while forbidding prescribed relation sizes -/

open Finset Green50Downsets Green51SixteenSites Green51PerfectColumns Green51TenDimensions
open scoped Classical
namespace Green51SmallCompletion
local notation "V" => Cube 11

def Clean (A : Finset V) : Prop :=
  ∀T⊆A,T.card∈({4,6,10,16}:Finset ℕ) → syndrome T≠0

theorem clean_mono {A B : Finset V} (h : A⊆B) (good : Clean B) : Clean A :=
  fun T sub c => good T (sub.trans h) c

private def gaps : Finset ℕ := {3,5,9,15}
private noncomputable def banned (A : Finset V) := A ∪ gaps.biUnion (sums A)

private theorem enough (A : Finset V) (cap : A.card≤12) : ∃x : V,x∉banned A := by
  have sum_bound : (banned A).card ≤ A.card + ∑j∈gaps,A.card.choose j := by
    apply (card_union_le A _).trans
    apply Nat.add_le_add_left
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro j _
    exact (card_image_le).trans_eq (card_powersetCard _ _)
  have bound : ∀k:Fin 13,k.val + ∑j∈gaps,k.val.choose j <2048 := by decide +kernel
  have less := bound ⟨A.card,by omega⟩
  by_contra! no
  have all := eq_univ_of_forall no
  rw [all,card_univ,show Fintype.card V=2048 by norm_num [Cube]] at sum_bound
  exact (Nat.not_lt_of_ge sum_bound) less

theorem grow {A : Finset V} (cap : A.card≤12) (good : Clean A) :
    ∃x : V,x∉A ∧ Clean (insert x A) := by
  obtain ⟨x,hx⟩ := enough A cap
  have fresh : x∉A := fun h => hx (mem_union_left _ h)
  refine ⟨x,fresh,fun T sub c zero => ?_⟩
  by_cases inside : x∈T
  · let U := T.erase x
    have subU : U⊆A := fun y hy => (mem_insert.mp (sub (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have cnt : U.card+1=T.card := card_erase_add_one inside
    have size : U.card∈gaps := by
      simp only [gaps,mem_insert,mem_singleton] at c ⊢
      omega
    have eq : syndrome U=x := by
      have h := T.add_sum_erase id inside
      change x+syndrome U=syndrome T at h
      exact add_left_cancel ((h.trans zero).trans (ZModModule.add_self x).symm)
    have hit : x∈sums A U.card := mem_image.mpr ⟨U,mem_powersetCard.mpr ⟨subU,rfl⟩,eq⟩
    exact hx (mem_union_right _ (mem_biUnion.mpr ⟨_,size,hit⟩))
  · exact good T (fun y hy => (mem_insert.mp (sub hy)).resolve_left (fun eq => inside (eq ▸ hy))) c zero

theorem reach_thirteen {A : Finset V} (cap : A.card≤13) (good : Clean A) :
    ∃B : Finset V,A⊆B ∧ B.card=13 ∧ Clean B := by
  induction h : 13-A.card generalizing A with
  | zero => exact ⟨A,Subset.rfl,by omega,good⟩
  | succ k ih =>
    obtain ⟨x,fresh,bigger⟩ := grow (by omega : A.card≤12) good
    have size := card_insert_of_notMem fresh
    obtain ⟨B,hB,cB,gB⟩ := ih (A:=insert x A) (by omega) bigger (by omega)
    exact ⟨B,(subset_insert x A).trans hB,cB,gB⟩

end Green51SmallCompletion
#print axioms Green51SmallCompletion.reach_thirteen
