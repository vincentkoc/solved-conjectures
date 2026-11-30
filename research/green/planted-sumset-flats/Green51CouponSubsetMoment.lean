import Green51SparseCouponTail
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The exponential moment of the number of prescribed labels observed -/

open scoped Pointwise

open Finset Green51RectangularGraphFlats
namespace Green51PlantedSumsetFlats
open scoped Classical
variable {Ω L : Type*} [Fintype Ω] [DecidableEq L]

noncomputable def observed (g : Ω→Finset L) (T : Finset L) (f : Ω) := T∩g f

theorem presence_sum (g : Ω→Finset L) (T : Finset L) :
    (∑ f : Ω, 2^(observed g T f).card)=
      ∑ S ∈ T.powerset, (univ.filter fun f : Ω => S⊆g f).card := by
  classical
  have eq (f : Ω) : (observed g T f).powerset=T.powerset.filter (fun S => S⊆g f) := by
    ext s;simp only [mem_powerset,mem_filter,observed,subset_inter_iff]
  calc _ = ∑ f : Ω, ∑ S ∈ T.powerset, if S⊆g f then 1 else 0 := by
         apply sum_congr rfl
         intro f _
         rw [←card_powerset,eq,card_filter]
       _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro S hs; rw [card_filter]

theorem subset_moment (g : Ω→Finset L) (T : Finset L) {a b : ℕ}
    (hits : ∀ S⊆T, (univ.filter fun f : Ω => S⊆g f).card*b^S.card ≤ a^S.card*Fintype.card Ω) :
    (∑ f : Ω, 2^(observed g T f).card)*b^T.card ≤ (a+b)^T.card*Fintype.card Ω := by
  rw [presence_sum,sum_mul,←sum_pow_mul_eq_add_pow a b T,sum_mul]
  apply sum_le_sum
  intro S hS
  have sub := mem_powerset.mp hS
  have card := card_le_card sub
  have h := Nat.mul_le_mul_right (b^(T.card-S.card)) (hits S sub)
  have split : b^T.card=b^S.card*b^(T.card-S.card) := by rw [←pow_add];congr 1;omega
  rw [split]
  nlinarith only [h]

theorem proximity_count (g : Ω→Finset L) (T : Finset L) {a b : ℕ} (t : ℕ)
    (hits : ∀ S⊆T, (univ.filter fun f : Ω => S⊆g f).card*b^S.card ≤ a^S.card*Fintype.card Ω) :
    (univ.filter fun f : Ω => t ≤ (observed g T f).card).card*2^t*b^T.card ≤
      (a+b)^T.card*Fintype.card Ω := by
  classical
  let P := univ.filter fun f : Ω => t ≤ (observed g T f).card
  have h : P.card*2^t ≤ ∑ f : Ω, 2^(observed g T f).card := calc
    _ = ∑ _f∈P,2^t := by simp
    _ ≤ ∑ f∈P,2^(observed g T f).card := sum_le_sum fun f hf => Nat.pow_le_pow_right (by decide) (mem_filter.mp hf).2
    _ ≤ ∑ f : Ω, 2^(observed g T f).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact Nat.zero_le _)
  exact (Nat.mul_le_mul_right _ h).trans (subset_moment g T hits)

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.observed
#print axioms Green51PlantedSumsetFlats.presence_sum
#print axioms Green51PlantedSumsetFlats.subset_moment
#print axioms Green51PlantedSumsetFlats.proximity_count
