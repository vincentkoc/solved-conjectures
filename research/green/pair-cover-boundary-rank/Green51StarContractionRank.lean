import Green51EqualEdgeDiscount
import Green51OddBoundaryWords

/-! # Dimension of binary edge labels controlling zero-syndrome odd boundaries -/

open scoped Pointwise

open Finset Module Green53ParityThreshold
open scoped BigOperators
namespace Green51BoundaryRank

variable {V : Type*} [DecidableEq V] {n : ℕ}

theorem slack_budget (Q : V → V → Word n) (sym : ∀ i j,Q i j=Q j i)
    (s : ℕ) (T : Finset V) (U : Submodule F (Word n)) (slack : ℕ) (ctrl : Allows Q T U slack) :
    s*T.card+(s+1)*Module.finrank F U≤(s+1)*n+s*(4*2^s+1)+2*s*slack := by
  classical
  induction h : T.card using Nat.strong_induction_on generalizing T U slack with
  | h k ih =>
    by_cases small : k≤4*2^s+1
    · have dim : Module.finrank F U≤ n := by simpa [Word] using U.finrank_le
      have a := Nat.mul_le_mul_left s small
      have b := Nat.mul_le_mul_left (s+1) dim
      omega
    · rcases meeting_or_pair Q T U with meet|⟨B,bt,size,z,zu,w⟩
      · obtain ⟨c,ct,I,S,it,d,dim,rep⟩ := large_star_of_meeting Q sym T U meet s (by omega)
        let D := T \ insert c I
        have ci : c∉I := fun h => (mem_erase.mp (it h)).1 rfl
        have sub : insert c I⊆T := insert_subset ct (it.trans (erase_subset _ _))
        have sz : D.card+(I.card+1)=T.card := by
          simpa only [D,card_insert_of_notMem ci] using card_sdiff_add_card_eq_card sub
        have step := ih D.card (by omega) D S slack (allows_remove Q T I c U S ctrl ct it rep) rfl
        have mulsize := congrArg (s*·) sz
        rw [h] at mulsize
        rw [dim] at step
        simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at mulsize step ⊢
        omega
      · obtain ⟨enough,next⟩ := discount_remove Q T B U ctrl bt (show B.card=2*2 from size) zu w
        have sz : (T\B).card+4=T.card := size ▸ card_sdiff_add_card_eq_card bt
        have step := ih (T\B).card (by omega) (T\B) U (slack-2) next rfl
        have mulsize := congrArg (s*·) sz
        have rest := congrArg ((2*s)*·) (show slack-2+2=slack by omega)
        rw [h] at mulsize
        simp only [Nat.mul_add] at mulsize rest
        have eq : 2*s*2=s*4 := by ring
        omega

theorem contraction_budget (Q : V → V → Word n) (sym : ∀ i j,Q i j=Q j i)
    (s : ℕ) (T : Finset V) (U : Submodule F (Word n)) (ctrl : Controls Q T U) :
    s*T.card+(s+1)*Module.finrank F U≤(s+1)*n+s*(4*2^s+1) :=
  by simpa using slack_budget Q sym s T U 0 ctrl

theorem zero_syndrome_budget (Q : V → V → Word n) (sym : ∀ i j,Q i j=Q j i)
    (T : Finset V) (zero : ∀ Y⊆T,∀ k,Reaches Q Y 0 k → Y.card≤ k) (s : ℕ) :
    s*T.card≤(s+1)*n+s*(4*2^s+1) := by
  have ctrl : Controls Q T ⊥ := by
    intro Y yt z hz k word
    have hz' : z=0 := by simpa using hz
    rw [hz'] at word
    exact zero Y yt k word
  simpa using contraction_budget Q sym s T ⊥ ctrl

theorem complete_star_budget [Fintype V] (Q : V → V → Word n) (sym : ∀ i j,Q i j=Q j i)
    (contract : Dominates Q) (s : ℕ) :
    s*Fintype.card V≤(s+1)*n+s*(4*2^s+1) := by
  have zero (Y : Finset V) (_ : Y⊆univ) (k : ℕ) (word : Reaches Q Y 0 k) : Y.card≤ k := by
    simpa [weight] using contract Y 0 k word
  simpa only [card_univ] using zero_syndrome_budget Q sym univ zero s

end Green51BoundaryRank

#print axioms Green51BoundaryRank.slack_budget
#print axioms Green51BoundaryRank.contraction_budget
#print axioms Green51BoundaryRank.zero_syndrome_budget
#print axioms Green51BoundaryRank.complete_star_budget
