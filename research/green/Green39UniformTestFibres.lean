import Green39MixedGrowthContainers
import Green39SparseCatalogueIntersections

/-! # Uniform slice bound for the intersections of all small-growth test sets -/

open Finset Green39ShortDifferenceContainer Green39MixedGrowthContainers Green39TripleCatalogue
open Green39SparseCatalogueIntersections Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39UniformTestFibres

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def crowded (K n t : ℕ) (A : Finset G) : Prop :=
  ∃ (T S : Finset G) (x : G),T.Nonempty ∧ T.card≤n ∧
    (T+S).card≤K*T.card ∧ t≤(A∩({x}-S)).card

theorem finite_tail {k b h K n t : ℕ} (fit : k≤Fintype.card G) (tk : t≤k)
    (pos : 0<b) (stop : (K+1)^h*n<b^h) :
    chance (crowded (G:=G) K n t) k ≤
      ((Fintype.card G*((h*b+1+1)*(Fintype.card G)^(h*b+1)):ℕ):ℝ)*
      (((K+1)^(h+h)*n).choose t:ℝ)*((k:ℝ)/Fintype.card G)^t := by
  classical
  let cap := (K+1)^(h+h)*n
  let J := (small (G:=G) (h*b+1)).filter fun D => (envelope h D).card≤cap
  let I := (univ : Finset G) ×ˢ J
  let C := fun j : G×Finset G => {j.1}-envelope h j.2
  have sizes (j : G×Finset G) (hj : j∈I) : (C j).card≤cap := by
    have bound := (mem_filter.mp (mem_product.mp hj).2).2
    calc
      (C j).card ≤ ({j.1} : Finset G).card*(envelope h j.2).card := card_sub_le
      _ ≤ cap := by simpa using bound
  have sub : good (crowded (G:=G) K n t) k ⊆ good (fun A => ∃ j∈I,t≤(A∩C j).card) k := by
    intro A ha
    obtain ⟨ac,T,S,x,ne,len,growth,dense⟩ := mem_good.mp ha
    obtain ⟨D,dl,inside,vol⟩ := encode T S ne pos growth ((Nat.mul_le_mul_left _ len).trans_lt stop)
    refine mem_good.mpr ⟨ac,(x,D),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨(Green39TripleCatalogue.small_iff ..).mpr dl,vol.trans (Nat.mul_le_mul_left _ len)⟩⟩,?_⟩
    exact dense.trans (card_le_card (inter_subset_inter_left (sub_subset_sub (show ({x} : Finset G) ⊆ {x} from Subset.rfl) inside)))
  have count : I.card ≤ Fintype.card G*((h*b+1+1)*(Fintype.card G)^(h*b+1)) := by
    rw [show I=(univ : Finset G) ×ˢ J from rfl,card_product,card_univ]
    exact Nat.mul_le_mul_left _ ((card_filter_le ..).trans (small_count _ Fintype.card_pos))
  calc
    _ ≤ chance (fun A => ∃ j∈I,t≤(A∩C j).card) k := by
      unfold chance
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)
    _ ≤ _ := (Green39SparseCatalogueIntersections.catalogue I C fit tk Fintype.card_pos sizes).trans (by
      unfold cap
      gcongr)

#print axioms finite_tail

end Green39UniformTestFibres
