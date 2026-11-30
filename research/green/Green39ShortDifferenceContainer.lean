import Green39IteratedTranslatePacking

/-! # A short set of generators for a difference set containing the test set

Each successful packing multiplies the cardinality by the chosen branching
factor. Before the iterated sumset is exhausted, one of the maximal packings
supplies the covering difference set.
-/

open Finset Green39IteratedTranslatePacking
open scoped Classical Pointwise

namespace Green39ShortDifferenceContainer

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def envelope (h : ℕ) (D : Finset G) : Finset G := h • D - h • D

private theorem mono_set {D E : Finset G} (sub : D⊆E) (i : ℕ) : i • D ⊆ i • E := by
  induction i with
  | zero => simp
  | succ i ih => simpa only [succ_nsmul] using add_subset_add ih sub

private theorem advance {D : Finset G} (z : 0 ∈ D) (i : ℕ) : i • D ⊆ (i+1) • D := by
  rw [succ_nsmul]
  exact subset_add_left _ z

private theorem stages (S : Finset G) (zero : 0 ∈ S) {b : ℕ} (pos : 0<b) (j : ℕ) :
    (∃ D ⊆ S, 0∈D ∧ D.card≤j*b+1 ∧ S⊆envelope j D) ∨
    ∃ D ⊆ S, 0∈D ∧ D.card≤j*b+1 ∧ ∃ R ⊆ j • D,R.card=b^j := by
  induction j with
  | zero =>
    right
    refine ⟨{0}, singleton_subset_iff.mpr zero,by simp,by simp,{0},?_,by simp⟩
    simp
  | succ j ih =>
    rcases ih with ⟨D,sub,zd,len,cover⟩ | ⟨D,sub,zd,len,R,inside,size⟩
    · left
      exact ⟨D,sub,zd,by rw [Nat.succ_mul];omega,
        cover.trans (sub_subset_sub (advance zd j) (advance zd j))⟩
    have ne : R.Nonempty := card_pos.mp (size ▸ pow_pos pos j)
    rcases step S R ne b with ⟨F,ft,fc,cov⟩ | ⟨F,ft,fc,big⟩
    · let E := D∪F
      have e0 : (0:G)∈E := mem_union_left _ zd
      have sf : F ⊆ E := subset_union_right
      have prev : R ⊆ j • E := inside.trans (mono_set subset_union_left j)
      have shift : F+R ⊆ (j+1) • E := by
        rw [add_comm F R,succ_nsmul]
        exact add_subset_add prev sf
      have diff : F+(R-R) ⊆ envelope (j+1) E := by
        rw [←add_sub_assoc]
        exact sub_subset_sub shift (prev.trans (advance e0 j))
      left
      refine ⟨E,union_subset sub ft,e0,?_,cov.trans diff⟩
      have count := card_union_le D F
      change (D∪F).card ≤ _
      rw [Nat.succ_mul]
      omega
    · let E := D∪F
      have prev : R ⊆ j • E := inside.trans (mono_set subset_union_left j)
      right
      refine ⟨E,union_subset sub ft,mem_union_left _ zd,?_,F+R,?_,?_⟩
      · have count := card_union_le D F
        change (D∪F).card ≤ _
        rw [Nat.succ_mul]
        omega
      · rw [add_comm F R,succ_nsmul]
        exact add_subset_add prev subset_union_right
      · rw [big,size,pow_succ,mul_comm]

theorem short_cover (S : Finset G) (zero : 0 ∈ S) {b : ℕ} (pos : 0<b) (h : ℕ)
    (stop : (h • S).card < b^h) :
    ∃ D ⊆ S, 0∈D ∧ D.card≤h*b+1 ∧ S⊆envelope h D ∧
      (envelope h D).card ≤ (h • S - h • S).card := by
  rcases stages S zero pos h with ⟨D,sub,zd,len,cover⟩ | ⟨D,sub,_,_,R,inside,size⟩
  · exact ⟨D,sub,zd,len,cover,card_le_card (sub_subset_sub (mono_set sub h) (mono_set sub h))⟩
  · have small := card_le_card (inside.trans (mono_set sub h))
    omega

#print axioms short_cover

end Green39ShortDifferenceContainer
