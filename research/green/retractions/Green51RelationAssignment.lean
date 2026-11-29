import Green51DirectionCapacity
import Green51SignaturePlacement
import Green51SignatureTests

/-! # Assigning directions to a shortest odd circuit -/

namespace Green51RelationAssignment
open Finset Green53ParityThreshold Green51GirthFrame Green51SignaturePacking Green51DirectionCapacity
open scoped Classical symmDiff
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

omit [AddCommGroup G] [Module F G] [DecidableEq G] in
/-- The two coordinate parities of the whole supply are determined by the even cuts. -/
theorem signature_zero (D : Finset G) (sig : G → K)
    (even : ∀ u, Even (D.filter (fun x => test u (sig x) = 1)).card) :
    (∑ x ∈ D, sig x) = 0 := by
  have vanish (u : Fin 3) : test u (∑ x ∈ D, sig x) = 0 := by
    rw [map_sum,weight,ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp (even u)
  have det : ∀ v : K, (∀ u, test u v = 0) → v = 0 := by decide
  exact det _ vanish

/-- Assign the outside directions to individual circuit points with prescribed total
signature in every fibre. -/
theorem assign {D C : Finset G} (hC : ShortestOddCircuit D C) (sig : G → K)
    (relations : ∀ u, let R := D.filter (fun x => test u (sig x) = 1)
      Even R.card ∧ (∑ x ∈ R, x) = 0) :
    ∃ dest : ↥(D \ C) → ↥C, ∀ c, (∑ j ∈ univ.filter (fun j => dest j = c), sig j) = sig c := by
  let O := D \ C
  have nonempty : C.Nonempty := by
    rw [←card_pos]
    have h := hC.2.1
    rw [Nat.odd_iff] at h
    omega
  obtain ⟨c, hc⟩ := nonempty
  have bounds (s t : Fin 3) (ne : s ≠ t) :
      (univ.filter (fun x : C => sig x = tag s)).card + (univ.filter (fun x : C => sig x = tag t)).card ≤
      (univ.filter (fun x : O => sig x = tag s)).card + (univ.filter (fun x : O => sig x = tag t)).card := by
    obtain ⟨u, hu⟩ := tests s t ne
    rw [subtype_hits C (fun x => sig x = tag s),subtype_hits C (fun x => sig x = tag t),
      subtype_hits O (fun x => sig x = tag s),subtype_hits O (fun x => sig x = tag t)]
    rw [pair_card C sig s t u ne hu,pair_card O sig s t u ne hu]
    let p := fun x => test u (sig x) = 1
    let R := D.filter p
    have lc : C ∩ R = C.filter p := by
      ext x
      simp only [R,mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hC.1 h.1,h.2⟩⟩
    have ro : R \ C = O.filter p := by ext x; simp [R,O,and_assoc,and_left_comm,and_comm]
    have h := capacity hC (filter_subset p D) (relations u).1 (relations u).2
    rw [lc,ro] at h
    exact h
  obtain ⟨slots,hits,cap⟩ := requests (fun x : C => sig x) (fun x : O => sig x) bounds
  apply fill ⟨c,hc⟩ _ _ slots hits cap
  rw [Finset.sum_coe_sort,Finset.sum_coe_sort]
  have z := signature_zero D sig (fun u => (relations u).1)
  have eq := sum_sdiff hC.1 (f := sig)
  rw [z] at eq
  exact eq_neg_of_add_eq_zero_left eq |>.trans (by
    exact neg_eq_of_add_eq_zero_left (ZModModule.add_self _))

end Green51RelationAssignment

#print axioms Green51RelationAssignment.signature_zero
#print axioms Green51RelationAssignment.assign
