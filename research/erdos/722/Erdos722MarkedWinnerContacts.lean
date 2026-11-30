import Erdos722OddPinnedCollisionRate
import Erdos722PairedOrbitCoupling
import Erdos722MarkedPoissonComparison

/-! Separate the four contact terms in a forced-pair switch and retain the old distinguished
pair's individual success indicator. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def winnerContacts (P T : Finset (Finset X × Finset X)) (g : Perm X) (U : Finset X) :=
  markedContacts (markedWinners P T g) (fun z => pairPoints (pairRelabel g z)) U

theorem winner_contacts_union (P T : Finset (Finset X × Finset X)) (g : Perm X) (U V : Finset X) :
    winnerContacts P T g (U∪V)=winnerContacts P T g U∪winnerContacts P T g V := by
  classical
  ext z
  simp only [winnerContacts,markedContacts,mem_filter,disjoint_union_right,mem_union]
  tauto

theorem erased_image_contacts (P T : Finset (Finset X × Finset X)) (g : Perm X) (s : Finset X × Finset X) :
    (winnerContacts P T g (pairPoints (pairRelabel g s))).erase s=markedWinners (otherTouchingPairs P s) T g := by
  classical
  ext z
  simp only [winnerContacts,markedContacts,markedWinners,otherTouchingPairs,mem_erase,mem_filter,
    ←map_pair_points,disjoint_map]
  tauto

theorem own_image_contacts_bound (P T : Finset (Finset X × Finset X)) (g : Perm X) (s : Finset X × Finset X) :
    (winnerContacts P T g (pairPoints (pairRelabel g s))).card≤
      (markedWinners (otherTouchingPairs P s) T g).card+(if s∈markedWinners P T g then 1 else 0) := by
  classical
  let W := winnerContacts P T g (pairPoints (pairRelabel g s))
  rw [←erased_image_contacts]
  change W.card≤(W.erase s).card+_
  by_cases near : s∈W
  · rw [if_pos (mem_filter.mp near).1,card_erase_add_one near]
  · rw [erase_eq_of_notMem near]
    exact Nat.le_add_right ..

theorem split_marked_exposure (P T : Finset (Finset X × Finset X)) {s t : Finset X × Finset X}
    (src : s∈P) (dst : t∈T) (shape : s.1.card=t.1.card ∧ s.2.card=t.2.card ∧ (s.2∩s.1).card=(t.2∩t.1).card)
    (nz : (pairPoints t).Nonempty) (g : Perm X) :
    let h := forceMarked s.1 s.2 t.1 t.2 g
    |(markedCount P T g:ℝ)+1-markedCount P T h|≤
      (((markedCount (otherTouchingPairs P s) T g+(if s∈markedWinners P T g then 1 else 0)+
          (winnerContacts P T g (pairPoints t)).card)+
        ((winnerContacts P T h (pairPoints (pairRelabel g s))).card+markedCount (otherTouchingPairs P s) T h):ℕ):ℝ) := by
  classical
  let h := forceMarked s.1 s.2 t.1 t.2 g
  let U := pairPoints (pairRelabel g s)
  let V := pairPoints t
  have target : pairRelabel h s=t := Prod.ext (force_marked_images shape g).1 (force_marked_images shape g).2
  have old : (winnerContacts P T g (U∪V)).card≤
      markedCount (otherTouchingPairs P s) T g+(if s∈markedWinners P T g then 1 else 0)+(winnerContacts P T g V).card := by
    rw [winner_contacts_union]
    exact (card_union_le ..).trans (Nat.add_le_add_right (own_image_contacts_bound P T g s) _)
  have new : ((winnerContacts P T h (U∪V)).erase s).card≤
      (winnerContacts P T h U).card+markedCount (otherTouchingPairs P s) T h := by
    have sub : (winnerContacts P T h (U∪V)).erase s⊆winnerContacts P T h U∪(winnerContacts P T h V).erase s := by
      rw [winner_contacts_union]
      intro z hz
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      exact (mem_union.mp hz).elim (mem_union_left _) (fun hv => mem_union_right _ (mem_erase.mpr ⟨ne,hv⟩))
    have eq : (winnerContacts P T h V).erase s=markedWinners (otherTouchingPairs P s) T h := by
      dsimp only [V]
      rw [←target,erased_image_contacts]
    exact ((card_le_card sub).trans (card_union_le ..)).trans_eq (by rw [eq];rfl)
  exact (marked_exposure_error P T src dst shape nz g).trans (by exact_mod_cast Nat.add_le_add old new)

#print axioms winnerContacts
#print axioms winner_contacts_union
#print axioms erased_image_contacts
#print axioms own_image_contacts_bound
#print axioms split_marked_exposure
end
end Erdos722.OddRegularPoisson
