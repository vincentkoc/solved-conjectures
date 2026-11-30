import Green51SparseSumCollisions
import Green51SparseSampleInclusion

/-! # The fourth-moment cost of losing distinct sums -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical Pointwise
variable {V X Y : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]

theorem forced_sum {ι : Type*} (e : V ≃ X × Y) (I : Finset ι) (labels : ι → Finset V)
    (l : ℕ) (sz : ∀ i ∈ I, (labels i).card = l) :
    (∑ f : X → Y, (I.filter fun i => labels i ⊆ sample e f).card) * Fintype.card Y ^ l ≤
      I.card * Fintype.card Y ^ Fintype.card X := by
  classical
  have transpose : (∑ f : X → Y, (I.filter fun i => labels i ⊆ sample e f).card) =
      ∑ i ∈ I, (containing e (labels i)).card := by
    simp only [containing, Finset.card_filter]
    rw [sum_comm]
  rw [transpose,sum_mul]
  calc
    _ ≤ ∑ _ ∈ I, Fintype.card Y ^ Fintype.card X := by
      apply sum_le_sum
      intro i hi
      rw [← sz i hi]
      exact forced_bound e _
    _ = _ := by simp

variable [AddCommGroup V]

theorem tie_restrict (S : Finset V) : ties (S.powersetCard 2) (fun w => ∑ x ∈ w, x) =
    (ties ((univ : Finset V).powersetCard 2) (fun w => ∑ x ∈ w, x)).filter
      (fun p => p.1 ∪ p.2 ⊆ S) := by
  classical
  ext p
  simp only [ties,mem_filter,mem_product,mem_powersetCard,subset_univ,true_and,union_subset_iff]
  tauto

theorem collision_mean (e : V ≃ X × Y) :
    (∑ f : X → Y, (ties ((sample e f).powersetCard 2) (fun w => ∑ x ∈ w, x)).card) *
      Fintype.card Y ^ 4 ≤ Fintype.card V ^ 3 * Fintype.card Y ^ Fintype.card X := by
  let I := ties ((univ : Finset V).powersetCard 2) (fun w => ∑ x ∈ w, x)
  have switch : (∑ f : X → Y, (ties ((sample e f).powersetCard 2) (fun w => ∑ x ∈ w, x)).card) =
      ∑ f : X → Y, (I.filter (fun p => p.1 ∪ p.2 ⊆ sample e f)).card :=
    sum_congr rfl fun f _ => congrArg Finset.card (tie_restrict (sample e f))
  rw [switch]
  exact (forced_sum e _ (fun p : Finset V × Finset V => p.1 ∪ p.2) 4
    (fun _ h => four_labels h)).trans (Nat.mul_le_mul_right _ possible_ties)

noncomputable def thin_samples (e : V ≃ X × Y) : Finset (X → Y) :=
  univ.filter fun f => Fintype.card X ^ 2 ≤ 8 * (ties ((sample e f).powersetCard 2) (fun w => ∑ x ∈ w, x)).card

theorem thin_bound (e : V ≃ X × Y) :
    (thin_samples e).card * Fintype.card X ^ 2 * Fintype.card Y ^ 4 ≤
      8 * Fintype.card V ^ 3 * Fintype.card Y ^ Fintype.card X := by
  classical
  let C := fun f : X → Y => (ties ((sample e f).powersetCard 2) (fun w => ∑ x ∈ w, x)).card
  have small : (thin_samples e).card * Fintype.card X ^ 2 ≤ 8 * ∑ f, C f := calc
    _ = ∑ _ ∈ thin_samples e, Fintype.card X ^ 2 := by simp
    _ ≤ ∑ f ∈ thin_samples e, 8*C f := sum_le_sum fun f hf => (mem_filter.mp hf).2
    _ ≤ ∑ f, 8*C f := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = _ := (mul_sum ..).symm
  have tot := Nat.mul_le_mul_left 8 (collision_mean e)
  exact (Nat.mul_le_mul_right _ small).trans (by simpa [C,Nat.mul_assoc] using tot)

theorem dense_when_outside (e : V ≃ X × Y) {f : X → Y} (hs : 4 ≤ Fintype.card X)
    (h : f ∉ thin_samples e) : Fintype.card X ^ 2 ≤ 8*(sample e f + sample e f).card := by
  classical
  let s := Fintype.card X
  let C := (ties ((sample e f).powersetCard 2) (fun w => ∑ x ∈ w, x)).card
  have low : 8*C < s^2 := Nat.lt_of_not_ge (fun a => h (mem_filter.mpr ⟨mem_univ _,a⟩))
  have loss := double_loss (sample e f)
  rw [sample_card,Nat.choose_two_right] at loss
  have eq : s*(s-1)+s=s^2 := by
    have plus : s-1+1=s := by dsimp [s];omega
    calc
      _ = s*(s-1+1) := by ring
      _ = _ := by rw [plus,pow_two]
  change s*(s-1)/2 ≤ _+C at loss
  have s4 : 4≤ s := hs
  have big : 3*s ≤ s^2 := by nlinarith [Nat.zero_le ((s-3)*s)]
  change s^2 ≤ _
  omega

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.forced_sum
#print axioms Green51SparseFlatMatchings.tie_restrict
#print axioms Green51SparseFlatMatchings.collision_mean
#print axioms Green51SparseFlatMatchings.thin_samples
#print axioms Green51SparseFlatMatchings.thin_bound
#print axioms Green51SparseFlatMatchings.dense_when_outside
