import Green21BoundedOddParts
import Green21InfiniteOrderColouring

/-! # The same finite palette for the positive integer Rado equation -/

namespace Green21DyadicIntegerPalette

open Finset Green21ExactDyadicOrder Green21DyadicForbiddenGaps Green21DyadicSubsetProfile
open Green21BoundedOddParts Green21ResidueOrderDigits Green21InfiniteOrderColouring

theorem minColours_controlled {k L : ℕ} (a : Fin k → ℤ) (ha : Controlled a L) :
    Green21.minColours a ≤ ((2^k)^2+1)*2^L := by
  classical
  cases k with
  | zero => simp [Green21.minColours_eq_zero]
  | succ k =>
    let S := orders a
    let A := Fin ((differences S).card+1) × ZMod (2^L)
    let code : ℕ → A := fun x => (colour (differences S) (ord x),digit (oddUnit x))
    have small : (differences S).card ≤ (2^(k+1))^2 :=
      (card_differences _).trans (Nat.pow_le_pow_left (card_orders a) 2)
    have card : Fintype.card A ≤ ((2^(k+1))^2+1)*2^L := by
      simpa [A] using Nat.mul_le_mul_right (2^L) (Nat.succ_le_succ small)
    let f := (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb card)
    apply Nat.sInf_le
    refine ⟨fun x => f (code x),?_⟩
    intro x pos mono zero
    let v := fun j => ord (x j:ℤ)
    let u := fun j => oddUnit (x j:ℤ)
    let r := v 0+S.sup id+1
    have fact (j) : (x j:ℤ)=(2:ℤ)^(v j)*u j := factor (by exact_mod_cast (pos j).ne')
    have sum : (2:ℤ)^r ∣ ∑ j∈univ,a j*(2^v j*u j) := by
      simp only [←fact,zero,dvd_zero]
    have raw (i j) : code (x i)=code (x j) := f.injective (mono i j)
    obtain ⟨J,_,bound⟩ := Green21DyadicGroupedEquation.groups a ha univ v u (u 0) (odd _)
      (fun j _ => agree (congrArg Prod.snd (raw j 0)))
      (fun i _ j _ s hs t ht e => separates S hs ht (congrArg Prod.fst (raw i j)) e)
      sum 0 (mem_univ _)
    have top : ord (∑ j∈J,a j) ≤ S.sup id := le_sup (f := id) (mem_orders a J)
    dsimp [r] at bound
    omega

theorem minColours_bounded {k B L : ℕ} (a : Fin k → ℤ) (bound : Bounded a B)
    (bits : B*(B+1)^(k-1)<2^L) (nonrado : ¬Green21.RadoCondition a) :
    Green21.minColours a ≤ ((2^k)^2+1)*2^L :=
  minColours_controlled a (controlled a bound (fun I hI hs => nonrado ⟨I,hI,hs⟩) bits)

end Green21DyadicIntegerPalette

#print axioms Green21DyadicIntegerPalette.minColours_bounded
