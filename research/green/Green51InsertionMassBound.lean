import Green51AffineRankTest
import Green51LocalizedOddSumTest

/-! # Bounds on excluded points and multiplicities in arbitrary finite binary spaces -/

open Finset Green50Downsets Green51TenDimensions
open scoped Classical
namespace Green51SaturationBounds
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

noncomputable def insertions (A : Finset G) :=
  univ.filter fun x => x∉A ∧ ¬∃p,FlatAt (insert x A) p

theorem representation_mass (A : Finset G) (j : ℕ) :
    ∑x : G,(representations A j x).card=A.card.choose j := by
  have h := Finset.card_eq_sum_card_fiberwise (s:=A.powersetCard j) (t:=univ) (f:=fun T => ∑a∈T,a)
    (fun _ _ => mem_univ _)
  exact h.symm.trans (card_powersetCard j A)

theorem insertion_bound {A : Finset G} (large : 5≤A.card) (safe : ¬∃p,FlatAt A p) :
    7*Fintype.card G ≤ 7*((insertions A).card+A.card+A.card.choose 3+A.card.choose 5)+A.card.choose 7 := by
  let m (j : ℕ) (x : G) := (representations A j x).card
  have point (x : G) : 7 ≤ (if x∈insertions A then 7 else 0)+(if x∈A then 7 else 0)+7*m 3 x+7*m 5 x+m 7 x := by
    by_cases inside : x∈A
    · rw [if_pos inside];omega
    rw [if_neg inside]
    by_cases enters : x∈insertions A
    · rw [if_pos enters];omega
    rw [if_neg enters]
    have bad : ∃p,FlatAt (insert x A) p := by
      by_contra bad;exact enters (mem_filter.mpr ⟨mem_univ _,inside,bad⟩)
    rcases blocked large safe bad with a|b|c
    · have : 0 < m 3 x := card_pos.mpr a;omega
    · have : 0 < m 5 x := card_pos.mpr b;omega
    · exact c.trans (Nat.le_add_left _ _)
  have h := sum_le_sum (s:=(univ : Finset G)) (fun x _ => point x)
  have count (T : Finset G) : (∑x : G,if x∈T then (7:ℕ) else 0)=T.card*7 := by
    simp [sum_ite]
  simp only [sum_add_distrib,←mul_sum,count,sum_const,card_univ,smul_eq_mul,m,representation_mass] at h
  omega

end Green51SaturationBounds
#print axioms Green51SaturationBounds.insertion_bound
