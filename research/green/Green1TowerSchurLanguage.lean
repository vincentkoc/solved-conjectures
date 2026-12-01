import Green1DyadicLocalCoordinates
import Green1WindowWords
import FormalConjectures.GreensOpenProblems.«1»

/-! Direct comparison with the unrestricted sum-free predicate of Green 1. -/

open Green1DyadicTowerEncoding Green1DyadicWindowTransfers Green1DyadicBoundaryStates
open Green1SchurWindowBits Green1DyadicLocalCoordinates Green1WindowWords Green1StateProfiles

namespace Green1TowerSchurLanguage

theorem selected_bit (w : List Digit) (t : ℕ) (p : Fin 12) :
    (block (w.drop t)).testBit p.val = true ↔ denote t p ∈ chosen w := by
  rw [bit_at,denote,mem_chosen]

theorem sum_free_iff (w : List Digit) : IsSumFree (chosen w : Set ℕ) ↔ Legal w := by
  rw [isSumFree_iff,legal_iff]
  constructor
  · intro H t
    apply (allowed_iff _).mpr
    intro p q r e a b c
    have ep : denote t p + denote t q = denote t r := by
      rw [scaled,scaled,scaled,← Nat.mul_add,e]
    apply H _ ((selected_bit _ _ _).mp a) _ ((selected_bit _ _ _).mp b)
    exact ep ▸ (selected_bit _ _ _).mp c
  · intro H x hx y hy hxy
    obtain ⟨⟨i,a⟩,_,ex⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨j,b⟩,_,ey⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨k,c⟩,_,ez⟩ := Finset.mem_image.mp hxy
    obtain ⟨t,p,q,r,e,ep,eq,er⟩ := located i j k a b c (by rw [ex,ey,ez])
    have hb (s : Fin 12) := (selected_bit w t s).mpr
    exact (allowed_iff _).mp (H t) p q r e
      (hb p (by rwa [ep,ex])) (hb q (by rwa [eq,ey])) (hb r (by rwa [er,ez]))

end Green1TowerSchurLanguage
