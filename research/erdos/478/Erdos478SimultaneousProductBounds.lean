import Erdos478WeightedSignedSlots

/-! # Simultaneous bounds for a mixed product set and its sign closure -/
namespace Erdos478.SignedProducts

open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private theorem certificate_budget {E O : Finset K} (h : Reflected E O)
    (free : ∀ x ∈ E∪O, -x ≠ x) (B : K → K → ℕ)
    (budget : ∀ x y,(codes (shape E O x) (shape E O y)).card≤B x y) :
    32*((products E O) \ {1,-1}).card ≤ ∑ x : K, ∑ y : K, B x y := by
  let P := products E O \ {1,-1}
  let C := certificates E O
  have fibre (z : K) (hz : z∈P) : 32≤(C.filter (fun t => decode t=z)).card := by
    obtain ⟨mem,nonneutral⟩ := mem_sdiff.mp hz
    obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp mem
    obtain ⟨he,ho⟩ := mem_product.mp xy
    exact h.fibre_bound he ho (free x (mem_union_left _ he)) (free y (mem_union_right _ ho))
      (by simpa only [mem_insert,mem_singleton] using nonneutral)
  have one (s t : Shape) : (∑ c : Code, if c ∈ codes s t then (1:ℕ) else 0) = (codes s t).card := by
    rw [sum_ite_mem]
    simp
  calc
    _ = ∑ _z∈P,32 := by simp [P,mul_comm]
    _ ≤ ∑ z∈P,(C.filter fun t => decode t=z).card := sum_le_sum fibre
    _ ≤ C.card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le ..
    _ = ∑ q : K × K, ∑ c : Code, if c∈codes (shape E O q.1) (shape E O q.2) then 1 else 0 := by
      change (certificates E O).card = _
      rw [certificates,card_filter,←univ_product_univ,sum_product]
    _ = ∑ x : K, ∑ y : K, (codes (shape E O x) (shape E O y)).card := by
      simp_rw [one]
      rw [←univ_product_univ,sum_product]
    _ ≤ _ := sum_le_sum (fun x _ => sum_le_sum (fun y _ => budget x y))

theorem Reflected.joint_stability {E O : Finset K} (h : Reflected E O) (free : ∀ x∈E∪O,-x≠x) :
    let k := fun x => kind (shape E O x)
    let e : ℤ := population k .even
    let o : ℤ := population k .odd
    let m : ℤ := population k .mixed
    let f : ℤ := population k .full
    let P := products E O
    160*(2*((P \ {1,-1}).card:ℤ)+((signs P \ {1,-1}).card:ℤ))+
        8*(e+o-m-3*f)^2+40*(e-o)^2 ≤ 192*((E∪O).card:ℤ)^2 := by
  dsimp only
  let k := fun x => kind (shape E O x)
  have first := certificate_budget h free (fun x y => capacity (k x) (k y)) (fun x y => code_count ..)
  have second := certificate_budget h.sign_closed (signs_free free) (fun x y => signCapacity (k x) (k y))
    (fun x y => by rw [saturated_shape,saturated_shape]; exact saturated_codes ..)
  rw [pair_capacity] at first
  rw [products_signs,sign_pair_capacity] at second
  have mass := (weight_population k).symm.trans h.total_weight
  zify at first second mass
  have sq := congrArg (fun z : ℤ => z^2) mass
  have id := joint_identity (population k .even) (population k .odd) (population k .mixed) (population k .full)
  nlinarith only [first,second,sq,id]

omit [Fintype K] in
private theorem remove_neutrals (P : Finset K) : P.card≤(P \ {1,-1}).card+2 := by
  have sub : P⊆(P \ {1,-1})∪{1,-1} := by intro x hx; by_cases hm : x∈({1,-1}:Finset K) <;> simp_all
  have sz : ({1,-1}:Finset K).card≤2 := by simpa using (card_insert_le (1:K) ({-1}:Finset K))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left sz _))

theorem Reflected.joint_bound {E O : Finset K} (h : Reflected E O) (free : ∀ x∈E∪O,-x≠x) :
    let P := products E O
    5*(2*P.card+(signs P).card)≤6*(E∪O).card^2+30 := by
  dsimp only
  let k := fun x => kind (shape E O x)
  have st := h.joint_stability free
  have a := remove_neutrals (products E O)
  have b := remove_neutrals (signs (products E O))
  dsimp only at st
  zify at a b ⊢
  nlinarith only [st,a,b,sq_nonneg ((population k .even:ℤ)+population k .odd-population k .mixed-3*population k .full),
    sq_nonneg ((population k .even:ℤ)-population k .odd)]

#print axioms Reflected.joint_stability
#print axioms Reflected.joint_bound
end Erdos478.SignedProducts
