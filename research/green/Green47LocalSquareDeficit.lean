import FormalConjectures.GreensOpenProblems.«47»

/-! For an odd prime each additional nonsquare residue uses a place in the
local allowance. Count the missing nonzero squares with zero kept separate. -/

namespace Green47LocalSquareDeficit

open Finset

noncomputable def squares (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  open Classical in univ.filter (fun a => a≠0 ∧ IsSquare a)

theorem square_count (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) :
    2*(squares p).card+1=p := by
  classical
  have each (a : ZMod p) : 2*(if a≠0 ∧ IsSquare a then (1:ℤ) else 0) =
      1 - (if a=0 then 1 else 0) + quadraticChar (ZMod p) a := by
    by_cases hz : a=0
    · simp [hz]
    by_cases hs : IsSquare a
    · simp [hz,hs,(quadraticChar_one_iff_isSquare hz).mpr hs]
    · simp [hz,hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have total := sum_congr (s₁ := (univ : Finset (ZMod p))) rfl (fun a _ => each a)
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,quadraticChar_sum_zero
    (by rwa [ZMod.ringChar_zmod_n] : ringChar (ZMod p) ≠ 2)] at total
  have eq : (2:ℤ)*(squares p).card = p-1 := by simpa [squares,sum_boole] using total
  omega

noncomputable def footprint (S : Set ℤ) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  ((fun a : ℤ => (a:ZMod p)) '' S).toFinite.toFinset

theorem mem_footprint {S : Set ℤ} {p : ℕ} [NeZero p] {x : ZMod p} :
    x ∈ footprint S p ↔ ∃ a∈S, (a:ZMod p)=x := by simp [footprint]

noncomputable def missing (S : Set ℤ) (p : ℕ) [NeZero p] : ℕ :=
  ((squares p) \ footprint S p).card

theorem count {p : ℕ} [Fact p.Prime] (odd : p≠2) (S : Set ℤ) (B : Finset (ZMod p))
    (inside : B ⊆ footprint S p) (outside : ∀ x∈B, ¬IsSquare x)
    (cap : (footprint S p).card ≤ (p+1)/2) : B.card ≤ missing S p+1 := by
  classical
  let I := squares p ∩ footprint S p
  have dis : Disjoint I B := disjoint_left.mpr fun x hx hb =>
    outside x hb (mem_filter.mp (mem_inter.mp hx).1).2.2
  have sub : I ∪ B ⊆ footprint S p := union_subset inter_subset_right inside
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis] at bound
  have eq := card_sdiff_add_card_inter (squares p) (footprint S p)
  have sq := square_count p odd
  change B.card ≤ ((squares p) \ footprint S p).card + 1
  change (squares p ∩ footprint S p).card + B.card ≤ _ at bound
  omega

end Green47LocalSquareDeficit

#print axioms Green47LocalSquareDeficit.squares
#print axioms Green47LocalSquareDeficit.square_count
#print axioms Green47LocalSquareDeficit.footprint
#print axioms Green47LocalSquareDeficit.mem_footprint
#print axioms Green47LocalSquareDeficit.missing
#print axioms Green47LocalSquareDeficit.count
