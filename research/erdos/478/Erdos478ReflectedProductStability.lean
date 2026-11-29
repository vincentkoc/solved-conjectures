import Erdos478SignedProductDecoder
import Erdos478SignedInversionCensus

/-! # A stable three-eighths bound for a reflected mixed product set -/
namespace Erdos478.SignedProducts

open Finset
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

def products (E O : Finset K) := (E ×ˢ O).image (fun q => q.1*q.2)

private theorem upper_tickets (E O : Finset K) :
    (certificates E O).card ≤ ∑ x : K, ∑ y : K, capacity (kind (shape E O x)) (kind (shape E O y)) := by
  have one (s t : Shape) : (∑ c : Code, if c ∈ codes s t then (1:ℕ) else 0) = (codes s t).card := by
    rw [sum_ite_mem]
    simp
  calc
    _ = ∑ q : K × K, ∑ c : Code, if c ∈ codes (shape E O q.1) (shape E O q.2) then 1 else 0 := by
      rw [certificates,card_filter,← univ_product_univ,sum_product]
    _ = ∑ x : K, ∑ y : K, (codes (shape E O x) (shape E O y)).card := by
      simp_rw [one]
      rw [← univ_product_univ,sum_product]
    _ ≤ _ := sum_le_sum (fun x _ => sum_le_sum (fun y _ => code_count _ _))

private theorem lower_tickets {E O : Finset K} (h : Reflected E O)
    (free : ∀ x ∈ E∪O, -x ≠ x) :
    32*((products E O) \ {1,-1}).card ≤ (certificates E O).card := by
  let S := products E O \ {1,-1}
  let T := certificates E O
  have each (z : K) (hz : z∈S) : 32 ≤ (T.filter (fun c => decode c = z)).card := by
    obtain ⟨mem,exc⟩ := mem_sdiff.mp hz
    obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp mem
    obtain ⟨he,ho⟩ := mem_product.mp xy
    exact h.fibre_bound he ho (free x (mem_union_left _ he)) (free y (mem_union_right _ ho))
      (by simpa only [mem_insert,mem_singleton] using exc)
  calc
    _ = ∑ _z ∈ S, 32 := by simp [S,mul_comm]
    _ ≤ ∑ z ∈ S, (T.filter (fun c => decode c = z)).card := sum_le_sum each
    _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le ..

/-- The deviations of the four anchor populations from equality are retained. -/
theorem Reflected.stability {E O : Finset K} (h : Reflected E O)
    (free : ∀ x ∈ E∪O, -x ≠ x) :
    let k := fun x => kind (shape E O x)
    let e : ℤ := population k .even
    let o : ℤ := population k .odd
    let m : ℤ := population k .mixed
    let f : ℤ := population k .full
    128*((products E O \ {1,-1}).card:ℤ) + 4*(e+o-2*f)^2 + 8*(e-o)^2 +
        3*m^2 + 4*m*(e+o+2*f) ≤ 48*((E∪O).card:ℤ)^2 := by
  dsimp only
  let k := fun x => kind (shape E O x)
  have mass := (weight_population k).symm.trans h.total_weight
  have bound := (lower_tickets h free).trans ((upper_tickets E O).trans_eq (pair_capacity k))
  zify at mass bound
  have sq := congrArg (fun t : ℤ => t^2) mass
  have id := capacity_identity (population k .even) (population k .odd)
    (population k .mixed) (population k .full)
  change 128*_ + 4*((population k .even:ℤ)+population k .odd-2*population k .full)^2 +
    8*((population k .even:ℤ)-population k .odd)^2 + 3*(population k .mixed:ℤ)^2 +
    4*(population k .mixed:ℤ)*(population k .even+population k .odd+2*population k .full) ≤ _
  nlinarith only [sq,bound,id]

theorem Reflected.product_bound {E O : Finset K} (h : Reflected E O)
    (free : ∀ x ∈ E∪O, -x ≠ x) :
    8*(products E O).card ≤ 3*(E∪O).card^2+16 := by
  let k := fun x => kind (shape E O x)
  let S := products E O
  have split : S.card ≤ (S \ {1,-1}).card + 2 := by
    have u := card_le_card (show S ⊆ (S \ {1,-1}) ∪ {1,-1} by intro x hx; by_cases hm : x∈({1,-1}:Finset K) <;> simp_all)
    have two : ({1,-1}:Finset K).card ≤ 2 := by simpa using (card_insert_le (1:K) ({-1}:Finset K))
    exact u.trans ((card_union_le ..).trans (Nat.add_le_add_left two _))
  have st := h.stability free
  dsimp only at st
  zify at split ⊢
  have pos : 0 ≤ (4:ℤ)*population k .mixed*(population k .even+population k .odd+2*population k .full) := by positivity
  nlinarith only [st,split,pos,sq_nonneg ((population k .even:ℤ)+population k .odd-2*population k .full),
    sq_nonneg ((population k .even:ℤ)-population k .odd),sq_nonneg (population k .mixed:ℤ)]

#print axioms Reflected.stability
#print axioms Reflected.product_bound
end Erdos478.SignedProducts
