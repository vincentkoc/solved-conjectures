import Green50Diameter
import Green53QuotientColumnSpan

/-! # Spanning diameter of projected Hamming columns -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking
namespace Green53GrowingRadiusCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem syndrome_word {n d r : ℕ} (hr : 2≤r) (Q : Cube n→ₗ[F] Cube d)
    (onto : Function.Surjective Q) (g : Frame n)
    (large : (r+2)*2^d<2^(r+1)*(column_alphabet Q g).card) (w : Cube d) :
    ∃ u : Fin r→Option (Fin n),Q (g.symm (∑ j,flip_word (u j)))=w := by
  classical
  let A := column_alphabet Q g
  have full := alphabet_span Q onto g
  have sz : (r+2)*Nat.card (Submodule.span F (A : Set (Cube d)))<2^(r+1)*A.card := by
    dsimp [A]; rw [full,Nat.card_congr (Submodule.topEquiv (R:=F) (M:=Cube d)).toEquiv,Nat.card_eq_fintype_card]
    simpa [Fintype.card_pi,ZMod.card] using large
  have exact_span := Green50Diameter.sum_eq_span_of_density hr A (mem_insert_self ..) sz
  have reach : w∈r • A := by
    change w∈(↑(r • A) : Set (Cube d))
    rw [exact_span,full]; trivial
  obtain ⟨v,hv⟩ := mem_nsmul.mp reach
  choose u hu using fun j : Fin r => alphabet_lift Q g (v j).property
  refine ⟨u,?_⟩
  rw [map_sum,map_sum]
  simpa only [hu,List.sum_ofFn] using hv

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.syndrome_word
