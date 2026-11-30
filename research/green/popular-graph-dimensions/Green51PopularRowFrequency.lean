import Green51PopularRowCharts
import Green51CommonOutputTail

/-! # Frequency of sparse derivative rows at a prescribed multiplicity -/

open scoped Pointwise

open Finset Green53BasisHoles Green51TypicalGraphDoubles Green51RectangularGraphFlats
namespace Green51PopularGraphDimensions
open scoped Classical

noncomputable def heavy_row {x m : ℕ} (f : Cube x→Cube m) (a : Cube x) (h : ℕ) : Finset (Cube m) :=
  univ.filter fun u => h≤(graph_reps f a u).card

theorem chart_bad_count {T V W : Type*} [Fintype T] [Fintype V] [Fintype W]
    (E : T≃V×W) (B : Finset T) (C : Finset W) (cover : ∀ f∈B, (E f).2∈C) :
    B.card≤Fintype.card V*C.card := by
  classical
  have sub : B.map E.toEmbedding ⊆ (univ:Finset V)×ˢC := by
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hz
    exact mem_product.mpr ⟨mem_univ _,cover f hf⟩
  simpa only [card_map,card_product,card_univ] using card_le_card sub

set_option maxHeartbeats 1200000 in
theorem row_bad_count {x m j : ℕ} (jm : j<x) (mx : m≤x) {a : Cube x} (ha : a≠0) :
    let b := (j+2)*2^j
    2^m*(univ.filter fun f : Cube x→Cube m => 2^(b+1)*(heavy_row f a (2*2^j)).card<2^m).card ≤
      4*2^b*Fintype.card (Cube x→Cube m) := by
  classical
  dsimp only
  let H := 2^j
  let d := 2^(x-(j+1))
  let b := (j+2)*H
  let J := Fin H
  let I := Fin d
  letI : DecidableEq J := fun a b => Classical.propDecidable (a=b)
  letI : DecidableEq I := fun a b => Classical.propDecidable (a=b)
  obtain ⟨R,e,step,size⟩ := additive_chart ha
  have xsize : 2*H*d=2^x := by
    dsimp [H,d]
    rw [show (2:ℕ)*2^j=2^(j+1) by rw [pow_succ,mul_comm],←pow_add]
    congr 1;omega
  have rs : Fintype.card ↥R=H*d := by
    have sc : Fintype.card (Cube x)=2^x := by simp [Cube,Fintype.card_pi]
    rw [sc,←xsize] at size
    rw [Fintype.card_coe]; nlinarith only [size]
  let z : (J×I)≃↥R := Fintype.equivOfCardEq (by simp [J,I,rs])
  let E := mark_words (y:=m) e z
  let B := univ.filter fun f : Cube x→Cube m => 2^(b+1)*(heavy_row f a (2*H)).card<2^m
  let C := rare_words J I (Cube m) b m
  have bound := chart_bad_count E B C (by
    intro f hf
    have sub : common_bins (E f).2 ⊆ heavy_row f a (2*H) := by
      intro u hu
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      simpa [J] using mark_multiplicity e step z f hu
    exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card sub)) (mem_filter.mp hf).2⟩)
  have fit : 2^m≤2*2^j*d := by change 2^m≤2*H*d;rw [xsize];exact Nat.pow_le_pow_right (by decide) mx
  have ct : 2^m*C.card≤4*2^b*Fintype.card (J→I→Cube m) := dyadic_common_tail_nat (Y:=Cube m) (J:=J) (I:=I) m j d (by simp [Cube,Fintype.card_pi])
    (by simp [J,H]) (by simp [I]) (by dsimp [d];positivity) fit
  have n := Fintype.card_congr E
  rw [Fintype.card_prod] at n
  change 2^m*B.card≤4*2^b*Fintype.card (Cube x→Cube m)
  rw [n]
  calc
    _ ≤ 2^m*(Fintype.card (↥R→Cube m)*C.card) := Nat.mul_le_mul_left _ bound
    _ = Fintype.card (↥R→Cube m)*(2^m*C.card) := by ring
    _ ≤ _ := by simpa only [mul_left_comm,mul_assoc] using Nat.mul_le_mul_left (Fintype.card (↥R→Cube m)) ct

end Green51PopularGraphDimensions

#print axioms Green51PopularGraphDimensions.heavy_row
#print axioms Green51PopularGraphDimensions.chart_bad_count
#print axioms Green51PopularGraphDimensions.row_bad_count
