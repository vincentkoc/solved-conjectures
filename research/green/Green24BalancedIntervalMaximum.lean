import Green24BalancedEndpointCeiling
import FormalConjectures.GreensOpenProblems.«24»

/-! # Exact finite maximum and extremizers under balanced residue occupancies -/

namespace Green24BalancedIntervalMaximum

open Finset Green24AffineEndpointCount Green24EndpointProgressions Green24EndpointEquality
open Green24BalancedEndpointCeiling

def segment (n : ℕ) := progression 0 1 n

theorem segment_eq (n : ℕ) : segment n = (range n).image Int.ofNat := by
  simp [segment,progression]
  rfl

theorem segment_card (n : ℕ) : (segment n).card=n := by
  simp [segment_eq,card_image_of_injective _ Int.ofNat_injective]

theorem segment_fibre (n r : ℕ) (small : r < 3) : occupancy (segment n) r = (n+2-r)/3 := by
  let f (j : ℕ) : ℤ := 3*(j:ℤ)+r
  have eq : fibre (segment n) r = (range ((n+2-r)/3)).image f := by
    apply Finset.ext
    intro x
    constructor
    · intro hx
      obtain ⟨mem,congr⟩ := mem_filter.mp hx
      rw [segment_eq] at mem
      obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
      have lim := mem_range.mp hi
      change (i:ℤ)%3 = (r:ℤ) at congr
      refine mem_image.mpr ⟨i/3,mem_range.mpr (by omega),?_⟩
      dsimp [f]
      omega
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      have top := mem_range.mp hj
      apply mem_filter.mpr
      constructor
      · rw [segment_eq]
        exact mem_image.mpr ⟨3*j+r,mem_range.mpr (by omega),by simp [f]⟩
      · dsimp [f]; omega
  change (fibre (segment n) r).card=_
  rw [eq,card_image_of_injective,card_range]
  intro j k h
  dsimp [f] at h
  omega

theorem segment_balanced (n : ℕ) : Balanced (segment n) := by
  intro r hr
  simp only [residues,mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  all_goals rw [segment_card]
  · have e := segment_fibre n 0 (by decide)
    norm_num only [Nat.cast_zero] at e
    omega
  · have e := segment_fibre n 1 (by decide)
    norm_num only [Nat.cast_one] at e
    omega
  · have e := segment_fibre n 2 (by decide)
    norm_num only [Nat.cast_ofNat] at e
    omega

/-- The exact maximum over all balanced sets of size n at least four. -/
theorem maximum {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {k : ℕ | ∃ A : Finset ℤ, A.card=n ∧ Balanced A ∧ k=(copies A).card} (ceiling n) := by
  constructor
  · refine ⟨segment n,segment_card n,segment_balanced n,?_⟩
    have b := balanced_ceiling (A:=segment n) (by simpa only [segment_card] using hn) (segment_balanced n)
    have eq := primitive_saturates (u:=0) (d:=1) (n:=n) (by decide)
    change (copies (segment n)).card = (endpoints (segment n)).card at eq
    simpa only [segment_card] using (eq.trans b).symm
  · rintro k ⟨A,rfl,bal,rfl⟩
    exact (extremizers hn bal).1

/-- The restricted construction also gives a witness for the pinned unrestricted
integer maximum. -/
theorem canonical_lower {n : ℕ} (hn : 4 ≤ n) : ceiling n ≤ Green24.max013AffineTranslates n := by
  obtain ⟨A,size,_balanced,exactCount⟩ := (maximum hn).1
  let S : Set ℕ := {k | ∃ B : Finset ℤ, B.card=n ∧ k=(copies B).card}
  change ceiling n ≤ sSup S
  refine le_csSup (s:=S) ?_ (show ceiling n ∈ S from ⟨A,size,exactCount⟩)
  refine ⟨n^2,?_⟩
  rintro k ⟨S,hS,rfl⟩
  simpa [copies,hS,pow_two] using card_filter_le (S ×ˢ S) (fun xy => xy.1 ≠ xy.2 ∧ xy.1+3*(xy.2-xy.1) ∈ S)

end Green24BalancedIntervalMaximum

#print axioms Green24BalancedIntervalMaximum.segment
#print axioms Green24BalancedIntervalMaximum.segment_eq
#print axioms Green24BalancedIntervalMaximum.segment_card
#print axioms Green24BalancedIntervalMaximum.segment_fibre
#print axioms Green24BalancedIntervalMaximum.segment_balanced
#print axioms Green24BalancedIntervalMaximum.maximum
#print axioms Green24BalancedIntervalMaximum.canonical_lower
