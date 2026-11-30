import Erdos478PoweredEndpointDegree

/-! Power relations among polynomial images of translated factorial-gap roots. -/
namespace Erdos478.PolynomialErasures
open Polynomial Finset LocalSpacing MultiplicativeErasures
noncomputable section

theorem real_polynomial_power_fibres {k m : ℕ} (e : Fin k ↪ ℝ) (exponent : 0<m)
    (P f : ℝ[X]) (positive : 0<P.natDegree) (nonzero : f≠0)
    (roots : ∀ i,f.IsRoot ((P.eval (e i))^m)) : k≤2*P.natDegree*f.natDegree := by
  classical
  let S := (univ : Finset (Fin k)).map e
  let T := f.roots.toFinset ×ˢ (univ : Finset Bool)
  let encode (x : ℝ) := ((P.eval x)^m,decide (0≤P.eval x))
  have maps : ∀ x∈S,encode x∈T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots nonzero).mpr (roots i)),mem_univ _⟩
  have bound (z : ℝ × Bool) (_ : z∈T) : (S.filter (fun x => encode x=z)).card≤P.natDegree := by
    let A := S.filter (fun x => encode x=z)
    by_cases empty : A=∅
    · change A.card≤_
      rw [empty,card_empty]
      exact Nat.zero_le _
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr empty
    let Q := P-C (P.eval y)
    have qnz : Q≠0 := by
      intro zero
      have eq := sub_eq_zero.mp zero
      have h : P.natDegree=0 := by rw [eq,natDegree_C]
      omega
    have inc : A⊆Q.roots.toFinset := by
      intro x hx
      have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have val : P.eval x=P.eval y := signed_power_injective exponent he
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots qnz).mpr
      simp [IsRoot,Q,val]
    exact (card_le_card inc).trans (Q.roots.toFinset_card_le.trans (Q.card_roots'.trans
      ((natDegree_sub_le ..).trans (by simp))))
  have c := card_le_mul_card_image_of_maps_to maps P.natDegree bound
  simp only [S,card_map,card_univ,Fintype.card_fin,T,card_product,Fintype.card_bool] at c
  have cap := f.roots.toFinset_card_le.trans f.card_roots'
  calc
    k≤P.natDegree*(f.roots.toFinset.card*2) := c
    _≤P.natDegree*(f.natDegree*2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cap)
    _=_ := by ring

#print axioms real_polynomial_power_fibres
end
end Erdos478.PolynomialErasures
