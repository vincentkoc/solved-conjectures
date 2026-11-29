import Erdos478QuotientSpanLayers

/-! # Counting ordered determinant pairs by their larger span -/
namespace Erdos478.AnchorQuotients
open Finset
open scoped Classical
noncomputable section
variable {ℓ v : ℕ}

def radius (z : Label ℓ v × Label ℓ v) := max z.1.span z.2.span

def shell (ℓ v Q H r : ℕ) := (pairs ℓ v Q H).filter (fun z => radius z=r)

theorem Label.span_le {a : Label ℓ v} {Q H : ℕ} (fit : a.Fits Q H) : a.span≤H := by
  cases a with
  | one => exact Nat.zero_le _
  | forward a | backward a => exact fit.2.2

theorem Label.eq_one_of_zero {a : Label ℓ v} (eq : a.span=0) : a=.one := by
  cases a with
  | one => rfl
  | forward a | backward a => exact False.elim (a.gap_pos.ne' eq)

theorem radius_bounds {Q H : ℕ} {z : Label ℓ v × Label ℓ v} (mem : z∈pairs ℓ v Q H) :
    0<radius z ∧ radius z≤H := by
  obtain ⟨fa,fb,ne⟩ := mem_pairs.mp mem
  constructor
  · by_contra! h
    have lo := le_max_left z.1.span z.2.span
    have hi := le_max_right z.1.span z.2.span
    unfold radius at h
    have x := Label.eq_one_of_zero (a:=z.1) (by omega)
    have y := Label.eq_one_of_zero (a:=z.2) (by omega)
    exact ne (by simp [x,y,Label.det,Label.num,Label.den])
  · exact max_le (Label.span_le fa) (Label.span_le fb)

/-- The number of pairs with maximum span exactly r grows linearly in r. -/
theorem shell_card {Q H r : ℕ} (hr : 0<r) :
    (shell ℓ v Q H r).card≤2*(2*(Q^2*H))*(1+2*(Q^2*H)*r) := by
  let U := (labels ℓ v Q H).filter fun a => a.span≤r
  let V := layer ℓ v Q H r
  have sub : shell ℓ v Q H r⊆(U ×ˢ V) ∪ (V ×ˢ U) := by
    rintro ⟨a,b⟩ hm
    obtain ⟨m,e⟩ := mem_filter.mp hm
    obtain ⟨fa,fb,_⟩ := mem_pairs.mp m
    change max a.span b.span=r at e
    have ma := mem_labels.mpr fa
    have mb := mem_labels.mpr fb
    rcases le_total a.span b.span with le | le
    · rw [max_eq_right le] at e
      exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨ma,le.trans e.le⟩,mem_filter.mpr ⟨mb,e⟩⟩)
    · rw [max_eq_left le] at e
      exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨ma,e⟩,mem_filter.mpr ⟨mb,le.trans e.le⟩⟩)
  have size := (card_le_card sub).trans (card_union_le ..)
  rw [card_product,card_product] at size
  have left : U.card≤1+2*(Q^2*H)*r := bounded_layers
  have right : V.card≤2*(Q^2*H) := layer_card hr
  exact size.trans ((Nat.add_le_add (Nat.mul_le_mul left right) (Nat.mul_le_mul right left)).trans (le_of_eq (by ring)))

#print axioms radius_bounds
#print axioms shell_card
end
end Erdos478.AnchorQuotients
