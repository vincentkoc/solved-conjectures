import Erdos722RegularTranslateAvoidance
import Erdos722RegularSixBudget
import Erdos722RegularFiveBudget
import Erdos722RegularQuintupleStabilizers
import Erdos722RegularDesignCounts

/-! Every linear family in the design range admits a labelling separating all regular translates. -/
namespace Erdos722.RegularPacking
open Finset Equiv CyclicPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

theorem linear_regular_labelling (D : Finset (Finset G)) {k : ℕ} (five : 5≤k)
    (uniform : ∀ A∈D,A.card=k) (meet : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card≤1)
    (space : k*(k-1)+1≤Fintype.card G) :
    ∃ e : Perm G,∀ g:G,g≠1 → ∀ A∈D,∀ B∈D,¬translateMatch A B (Equiv.mulRight g) e := by
  let v := Fintype.card G
  have cnt := linear_pair_count D uniform meet
  have small := Nat.mul_le_mul_left k (show 4≤k-1 by omega)
  have room : 2*k≤Fintype.card G := by omega
  by_cases six : 6≤k
  · have small' := Nat.mul_le_mul_left k (show 5≤k-1 by omega)
    have hv : 31≤v := by dsimp [v];omega
    have cost : 15≤k.choose 2 := (by decide : 15≤Nat.choose 6 2).trans (Nat.choose_le_choose 2 six)
    have bnd := linear_block_bound cnt (by decide : 0<15) cost
    norm_num at bnd
    apply avoid_regular_matches D uniform meet room
      (15/(((v:ℝ)-2)*(v-4)*(v-6)))
    · intro g ng
      exact (regular_self_ratio ng six room).trans (floor_self_bound hv)
    · exact six_packing_budget six space bnd
  · obtain rfl : k=5 := by omega
    have co : D.card*10≤v.choose 2 := cnt
    have hv : 21≤v := space
    by_cases big : 25≤v
    · have bnd := linear_block_bound co (k:=5) (by decide : 0<10) (by decide)
      norm_num at bnd
      apply avoid_regular_matches D uniform meet room (((v/5:ℕ):ℝ)/(v.choose 5:ℝ))
      · intro g ng
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast quintuple_fixed_cap ng
      · exact five_packing_budget big bnd
    · have cop : v.Coprime 5 := by interval_cases v <;> decide
      apply avoid_regular_matches D uniform meet room 0
      · intro g ng
        simp [quintuple_coprime_free ng cop]
      · exact small_five_packing_budget hv (by omega) co

theorem every_regular_pair_labelling {D : Finset (Finset G)} {k : ℕ} (des : D.IsBlockDesign 2 k)
    (five : 5≤k) (proper : k<Fintype.card G) :
    ∃ e : Perm G,∀ g:G,g≠1 → ∀ A∈D,∀ B∈D,¬translateMatch A B (Equiv.mulRight g) e := by
  have enough : 2≤(univ : Finset G).card := by rw [card_univ];omega
  obtain ⟨T,_,two⟩ := exists_subset_card_eq enough
  obtain ⟨B,⟨b,_⟩,_⟩ := des.2 T two
  have lt : B.card<(univ : Finset G).card := by rw [card_univ,des.1 _ b];exact proper
  obtain ⟨x,_,out⟩ := exists_mem_notMem_of_card_lt_card lt
  exact linear_regular_labelling D five des.1 (design_meet des) (order_of_external_point des b out)

#print axioms linear_regular_labelling
#print axioms every_regular_pair_labelling
end
end Erdos722.RegularPacking
