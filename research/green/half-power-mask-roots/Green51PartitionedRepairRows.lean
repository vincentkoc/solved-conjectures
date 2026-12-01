import Green51ActiveFibreBudgets
import Green51LocalSlopeCoverage

/-! # Covering all selected fibres by adjoining the color classes in turn -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise BigOperators

namespace Green51SharedLines

theorem extend_family {V I : Type*} [AddCommGroup V] [DecidableEq V] [DecidableEq I]
    (D T : Finset V) (S : Finset I) (targets : I → Finset V) (cost : I → ℕ)
    (clean : Disjoint (T+T) D)
    (step : ∀ i ∈ S,∀ B : Finset V,Disjoint (B+B) D → B.card+cost i ≤ T.card+∑ j ∈ S,cost j →
      ∃ C : Finset V,B ⊆ C ∧ C.card ≤ B.card+cost i ∧ Disjoint (C+C) D ∧ targets i ⊆ C+C) :
    ∃ W : Finset V,T ⊆ W ∧ W.card ≤ T.card+∑ i ∈ S,cost i ∧ Disjoint (W+W) D ∧
      ∀ i ∈ S,targets i ⊆ W+W := by
  induction S using Finset.induction_on with
  | empty => exact ⟨T,Subset.rfl,by simp,clean,by simp⟩
  | @insert i S absent ih =>
    rw [sum_insert absent] at step ⊢
    obtain ⟨B,tb,bc,bb,each⟩ := ih (fun j hj C good bound =>
      step j (mem_insert_of_mem hj) C good (by omega))
    obtain ⟨W,bw,wc,ww,here⟩ := step i (mem_insert_self ..) B bb (by omega)
    refine ⟨W,tb.trans bw,by omega,ww,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · exact here
    · exact (each j old).trans (add_subset_add bw bw)

variable {Q K C : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Fintype C] [DecidableEq C] [Nonempty C]

theorem fill_colours (D T Z : Finset (Q × K)) (Y : Finset Q) (A B : Finset K)
    (full : A+B=univ) (two : ∀ j : Q,j+j=0) (safe : ∀ d ∈ D,d.1≠0)
    (clean : Disjoint (T+T) D) (allow : Disjoint Z D) (rows : ∀ z ∈ Z,z.1 ∈ Y)
    (h k n : ℕ) (kp : 0 < k) (size : Z.card < k^n) (fib : ∀ j ∈ Y,mass D j ≤ h)
    (room : (2*min D.card (h+(Y.card*h+D.card)/Fintype.card C)*(Fintype.card Kˣ*B.card)+
      h*((A-A).card+(B-B).card)*Fintype.card K)*(2*k) ≤ Fintype.card Kˣ*Fintype.card K)
    (cap : 2*D.card*(T.card+n*(Fintype.card C*A.card+Y.card*B.card))*(2*k) ≤ Fintype.card (Q × K)) :
    ∃ W : Finset (Q × K),T ⊆ W ∧ W.card ≤ T.card+n*(Fintype.card C*A.card+Y.card*B.card) ∧
      Disjoint (W+W) D ∧ Z ⊆ W+W := by
  classical
  obtain ⟨f,load⟩ := colour_bank (C := C) two D Y h
  let S (a : C) := Y.filter fun i => f i=a
  let targets (a : C) := Z.filter fun z => f z.1=a
  let cost (a : C) := n*(A.card+(S a).card*B.card)
  have sumrows : ∑ a : C,(S a).card=Y.card := by
    simpa [S] using sum_card_fiberwise_eq_card_filter Y univ f
  have sumcost : ∑ a : C,cost a=n*(Fintype.card C*A.card+Y.card*B.card) := by
    simp only [cost,←mul_sum,sum_add_distrib,←sum_mul,sumrows,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  have step (a : C) (_ : a ∈ (univ : Finset C)) (U : Finset (Q × K))
      (ss : Disjoint (U+U) D) (budget : U.card+cost a ≤ T.card+∑ i : C,cost i) :
      ∃ W : Finset (Q × K),U ⊆ W ∧ W.card ≤ U.card+cost a ∧ Disjoint (W+W) D ∧ targets a ⊆ W+W := by
    have sfib (i : Q) (hi : i ∈ S a) := fib i (mem_filter.mp hi).1
    refine fill_visible full (S a) D two safe kp sfib ?_ n U (targets a) ss ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨inY,colour⟩ := mem_filter.mp hj
      have localBound := load j inY
      rw [colour,mul_comm (Fintype.card C)] at localBound
      have bounded := (Nat.le_div_iff_mul_le (Fintype.card_pos (α := C))).mpr localBound
      have small := (visible_mass two D safe hj sfib).trans (Nat.add_le_add_left bounded _)
      have clip := le_min (show (visible D (S a) j).card ≤ D.card from card_le_card (filter_subset _ _)) small
      exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 clip)) _)).trans room
    · intro z hz
      obtain ⟨mem,colour⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨rows z mem,colour⟩
    · exact allow.mono_left (filter_subset _ _)
    · rw [sumcost] at budget
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ budget)).trans cap
    · exact (card_filter_le ..).trans_lt size
  obtain ⟨W,inc,sz,ss,hit⟩ := extend_family D T univ targets cost clean step
  refine ⟨W,inc,sz.trans_eq (congrArg (T.card+·) sumcost),ss,?_⟩
  intro z hz
  exact hit (f z.1) (mem_univ _) (mem_filter.mpr ⟨hz,rfl⟩)

end Green51SharedLines

#print axioms Green51SharedLines.extend_family
#print axioms Green51SharedLines.fill_colours
