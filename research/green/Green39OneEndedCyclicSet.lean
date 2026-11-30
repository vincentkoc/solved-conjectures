import Green39PrimeFewEnds

/-! # A proper one-ended set in a prime cyclic direction is an interval -/

open Finset Green39ProgressionErosion Green39PrimeFewEnds
open scoped Classical Pointwise

namespace Green39OneEndedCyclicSet

variable {p : ℕ} [Fact p.Prime]

theorem reach (U : Finset (ZMod p)) (proper : U≠univ) {d x : ZMod p} (nz : d≠0) (xin : x∈U) :
    ∃ i < U.card,x+i • d∈ends U d := by
  obtain ⟨y,hy⟩ : ∃ y,y∉U := by
    by_contra! all
    exact proper (eq_univ_of_forall all)
  let a := ((y-x)/d).val
  have go : x+a • d=y := by
    simp [a,nsmul_eq_mul,div_mul_cancel₀ _ nz]
  have missing : ∃ i : ℕ,x+i • d∉U := ⟨a,go ▸ hy⟩
  let t := Nat.find missing
  have exit' : x+t • d∉U := Nat.find_spec missing
  have first (i : ℕ) (hi : i < t) : x+i • d∈U := by
    by_contra out
    exact Nat.find_min missing hi out
  have tp : 0 < t := by
    by_contra! zero
    have eq : t=0 := by omega
    simp [eq,xin] at exit'
  have cap : t ≤ p := (Nat.find_min' missing (show x+a • d∉U from go ▸ hy)).trans ((ZMod.val_lt _).le)
  have sz : t ≤ U.card := by
    let B := (interval d t).image (fun z => x+z)
    have eq : B.card=t := by
      change ((interval d t).image (fun z => x+z)).card=t
      rw [card_image_of_injective _ (add_right_injective _),interval_card nz cap]
    rw [←eq]
    apply card_le_card
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact first i (mem_range.mp hi)
  have prev : t-1+1=t := by omega
  refine ⟨t-1,by omega,mem_filter.mpr ⟨first _ (by omega),?_⟩⟩
  rw [add_assoc,←succ_nsmul,prev]
  exact exit'

theorem interval_form (U : Finset (ZMod p)) (nonempty : U.Nonempty) (proper : U≠univ)
    {d : ZMod p} (nz : d≠0) (one : (ends U d).card ≤ 1) :
    ∃ z : ZMod p, U=(interval (-d) U.card).image (fun y => z+y) := by
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨i,_,hi⟩ := reach U proper nz ha
  let z := a+i • d
  have unique (u : ZMod p) (hu : u∈ends U d) : u=z := (card_le_one.mp one) _ hu _ hi
  refine ⟨z,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨j,hj,hit⟩ := reach U proper nz hx
    have endpt := unique _ hit
    apply mem_image.mpr
    refine ⟨j • (-d),mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩,?_⟩
    rw [←endpt];simp
  · rw [card_image_of_injective _ (add_right_injective _),interval_card (neg_ne_zero.mpr nz)]
    simpa [ZMod.card] using card_le_univ U

#print axioms reach
#print axioms interval_form

end Green39OneEndedCyclicSet
