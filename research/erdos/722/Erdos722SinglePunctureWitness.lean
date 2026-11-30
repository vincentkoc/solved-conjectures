import Erdos722PrimeExponentPunctures
import Erdos722InducedPunctureIncidence

/-! A single successful puncture does not recognize a subline. Over every
binary field of odd degree at least three, each prescribed point is the sole
successful puncture of some five-point set. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

theorem insert_center_closed {t : OnePoint K} {B : Finset (OnePoint K)}
    (hb : centered t B) : closedAt t (insert t B) := by
  intro C hc h3
  obtain ⟨T,inc,size⟩ := exists_subset_card_eq h3
  have tc := inc.trans inter_subset_left
  have away : t∉T := fun h ↦ center_omitted hc (tc h)
  have tb : T⊆B := by
    intro x hx
    exact (mem_insert.mp ((mem_inter.mp (inc hx)).2)).resolve_left (fun he ↦ away (he ▸ hx))
  have eq := (centered_triple t T size away).unique ⟨hc,tc⟩ ⟨hb,tb⟩
  exact eq ▸ subset_insert t B

theorem single_hole_witness {d : ℕ} (ord : Nat.card K=2^d) (large : 3≤d)
    (odd : ¬2∣d) (t : OnePoint K) :
    ∃ U : Finset (OnePoint K), t∈U ∧ U.card=5 ∧
      ∀ s∈U, (induced U s).IsBlockDesign 3 4 ↔ s=t := by
  classical
  have points : Fintype.card (OnePoint K)=2^d+1 := by
    rw [show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option,
      ←Nat.card_eq_fintype_card,ord]
  have enough : 3≤(univ.erase t).card := by
    rw [card_erase_of_mem (mem_univ t),card_univ,points]
    have pow := Nat.pow_le_pow_right (by decide : 0<2) large
    omega
  obtain ⟨T,sub,three⟩ := exists_subset_card_eq enough
  have away : t∉T := fun h ↦ (mem_erase.mp (sub h)).1 rfl
  obtain ⟨B,⟨center,_⟩,_⟩ := centered_triple t T three away
  let U := insert t B
  have size : U.card=5 := by
    have out := center_omitted center
    obtain ⟨g,_,flat⟩ := center
    have four : B.card=4 := by simpa only [move,card_map] using flat.2.1
    rw [show U=insert t B from rfl,card_insert_of_notMem out,four]
  have ht : t∈U := mem_insert_self _ _
  have ct := insert_center_closed center
  refine ⟨U,ht,size,fun s hs ↦ ?_⟩
  rw [induced_iff_closed]
  refine ⟨fun closed ↦ ?_,fun eq ↦ eq ▸ ct⟩
  by_contra ne
  obtain ⟨e,_,ed,eq⟩ := line_order ord
    ((two_hole_criterion (show 3≤U.card by omega) hs ht ne).mp ⟨closed,ct⟩)
  have power : 2^e=2^2 := by omega
  exact odd ((Nat.pow_right_injective (by decide : 1<2) power) ▸ ed)

#print axioms insert_center_closed
#print axioms single_hole_witness
end Erdos722.TwoPunctures
