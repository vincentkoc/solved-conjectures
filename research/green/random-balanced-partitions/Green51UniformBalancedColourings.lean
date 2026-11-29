import Green51BalancedWordPermutations
import Green51PermutationEventFractions

/-! # The probability on labelled words of prescribed sizes -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51PartitionFailure
variable {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ}

def quota_words (f : X → Fin L) : Finset (X → Fin L) :=
  univ.filter fun g => ∀ i,(word_cell f i).card=(word_cell g i).card

theorem shuffle_in_quota (f : X → Fin L) (e : Equiv.Perm X) : f ∘ e∈quota_words f :=
  mem_filter.mpr ⟨mem_univ _,fun i => by rw [←shuffle_word_cell,card_map]⟩

theorem word_table (f : X → Fin L) (R : (X → Fin L) → Prop) :
    (univ.filter (fun e : Equiv.Perm X => R (f ∘ e))).card =
      ((quota_words f).filter R).card*(univ.filter (fun e : Equiv.Perm X => f ∘ e=f)).card := by
  classical
  let D := univ.filter (fun e : Equiv.Perm X => R (f ∘ e))
  let W := (quota_words f).filter R
  let v := fun e : Equiv.Perm X => f ∘ e
  have maps : (D:Set (Equiv.Perm X)).MapsTo v W := by
    intro e he
    exact mem_filter.mpr ⟨shuffle_in_quota f e,(mem_filter.mp he).2⟩
  have law (w) (hw : w∈W) : (D.filter (fun e => v e=w)).card=
      (univ.filter (fun e : Equiv.Perm X => f ∘ e=f)).card := by
    obtain ⟨valid,hR⟩ := mem_filter.mp hw
    have same : D.filter (fun e => v e=w)=univ.filter (fun e : Equiv.Perm X => f ∘ e=w) := by
      ext e
      simp only [D,v,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
      intro h
      exact h ▸ hR
    rw [same,word_fibre_count f w (mem_filter.mp valid).2]
  change D.card=W.card*_
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl law]
  simp

theorem uniform_word_fraction (A : Finset X) (f : A → Fin L) (R : (A → Fin L) → Prop) :
    perm_fraction A (fun e => R (f ∘ e)) =
      (((quota_words f).filter R).card:ℝ)/(quota_words f).card := by
  classical
  let s := (univ.filter (fun e : Equiv.Perm A => f ∘ e=f)).card
  have s_pos : 0 < s := card_pos.mpr ⟨Equiv.refl _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have den := word_table f (fun _ => True)
  have den' : Fintype.card (Equiv.Perm A) = (quota_words f).card*s := by simpa [s] using den
  have top := word_table f R
  unfold perm_fraction perm_count
  rw [top,den',Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast (Nat.ne_of_gt s_pos) : (s:ℝ)≠0)

end Green51PartitionFailure

#print axioms Green51PartitionFailure.quota_words
#print axioms Green51PartitionFailure.shuffle_in_quota
#print axioms Green51PartitionFailure.word_table
#print axioms Green51PartitionFailure.uniform_word_fraction
