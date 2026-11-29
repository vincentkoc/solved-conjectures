import Green51DenseRootFactorization

/-! # An upper count for rows with multiple root orbits at the largest outside size -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Finset
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem transversal_scale (m : ℕ) : 2^m*8^(m/2)≤8^m := by
  rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dense_upper {m j : ℕ} (pos : 0< m) (ord : Fintype.card V=8*m) (pow : 4*m=2^j) :
    let s := (4*m).sqrt
    let h := Fintype.card V
    (irregularRows V (4*m)).card≤(s+1)*h^(s+3)*(m/2+2)*8^m := by
  dsimp only
  let frames := (univ : Finset (V×V×V)).biUnion (fun g => frameRows g m)
  let short := shortSets V (4*m).sqrt
  have enc : irregularRows V (4*m) ⊆ (short×ˢframes).image (fun z => z.1+z.2) := by
    intro B hB
    obtain ⟨C,D,g,hc,hd,eq⟩ := row_encoding pos ord pow hB
    exact mem_image.mpr ⟨(C,D),mem_product.mpr ⟨hc,mem_biUnion.mpr ⟨g,mem_univ _,hd⟩⟩,eq⟩
  have frame : frames.card ≤ (Fintype.card V)^3 * ((m/2+2)*8^m) := by
    have each (g : V×V×V) : (frameRows g m).card ≤ (m/2+2)*8^m := by
      have h := Nat.mul_le_mul_left (m/2+1) (transversal_scale m)
      exact (frameRows_card g ord).trans (by nlinarith only [h])
    have b := (card_biUnion_le (s:=(univ : Finset (V×V×V))) (t:=fun g => frameRows g m)).trans
      (sum_le_sum (s:=univ) (fun g _ => each g))
    simpa [frames,Fintype.card_prod,pow_succ,Nat.mul_assoc] using b
  have sizes := (card_le_card enc).trans card_image_le
  rw [card_product] at sizes
  exact sizes.trans ((Nat.mul_le_mul (shortSets_card V _) frame).trans_eq (by rw [pow_add]; ring))

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.transversal_scale
#print axioms Green51ExceptionalRoots.dense_upper
