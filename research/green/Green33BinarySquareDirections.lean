import Green33WuSeedPropagation
import Green33RadiusTwoSyndromes

/-! Binary radius-two syndromes as plane direction sets. The covering-code
parameters are due to Davydov, Marcugini, Pambianco and Wu (Theorem 5.8).
The direction set uses one point off the parabola. -/

open Finset Green33Hyperbola Green33AffineSecants
open scoped Classical

namespace Green33BinaryDirections

theorem exact_basis (t : ℕ) (ht : 14 ≤ t) :
    ∃ S : Finset (Cube (2*t)), S.card=51*2^(t-5) ∧ CoversNonzero S := by
  obtain ⟨c,⟨S,f,sz,rain⟩,_⟩ := all_ready t ht
  have decomp : 2^t=2^(t-5)*32 := by rw [←show (2:ℕ)^5=32 by decide,←pow_add,Nat.sub_add_cancel (by omega)]
  rw [decomp] at sz
  exact ⟨S,by nlinarith only [sz],rainbow_cover rain⟩

theorem exact_columns (t : ℕ) (ht : 14 ≤ t) :
    ∃ C : Finset (Cube (2*t)), 0∉C ∧ C.card+1=51*2^(t-5) ∧ RadiusAtMostTwo C := by
  classical
  obtain ⟨S,sz,cov⟩ := exact_basis t ht
  obtain ⟨C,out,card,full⟩ := columns_of_basis cube_two cov (card_pos.mp (by rw [sz];positivity))
  exact ⟨C,out,card.trans sz,full⟩

/-- In every binary field of order q=2^(2t), t≥14, exactly
51*2^(t−5)+1 points determine every direction, and just one lies off y=x². -/
theorem binary_square_planes (t : ℕ) (ht : 14 ≤ t) (F : Type*) [Field F] [Fintype F]
    [CharP F 2] (ord : Fintype.card F=2^(2*t)) : ∃ P : Finset (F×F),
    P.card=51*2^(t-5)+1 ∧ directions P=univ ∧ (P.filter (fun w => w.2≠w.1^2)).card=1 := by
  classical
  obtain ⟨S,sz,cov⟩ := exact_basis t ht
  obtain ⟨e⟩ := elementary_equiv (cube_two (n:=2*t)) (fun x : F => CharTwo.add_self_eq_zero x)
    ((cube_card (2*t)).trans ord.symm)
  obtain ⟨P,card,full,off⟩ := one_corner _ (rainbow_cover (transport_rainbow e (show Rainbow S id from cov)))
  rw [card_map,sz] at card
  exact ⟨P,card,directions_full full,off⟩

end Green33BinaryDirections

#print axioms Green33BinaryDirections.exact_basis
#print axioms Green33BinaryDirections.exact_columns
#print axioms Green33BinaryDirections.binary_square_planes
