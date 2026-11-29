import Erdos478BoundedDoublingGrowth
import Mathlib.Data.Fintype.Pigeonhole

/-! The union of all sumsets of orders at most sB receives the finite
coefficient grid. A cardinality deficit forces two distinct power words. -/
namespace Erdos478.MultiplicativeErasures
open Finset DoublingErasures
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem truncated_growth (A : Finset G) (non : A.Nonempty) {K T : ℕ}
    (small : (A+A).card≤K*A.card) :
    ((range (T+1)).biUnion (fun j => j • A)).card≤(T+1)^(K^4+1)*(K^2*A.card) := by
  calc
    _≤∑ j∈range (T+1),(j • A).card := card_biUnion_le
    _≤∑ _∈range (T+1),(T+1)^(K^4)*(K^2*A.card) := by
      apply sum_le_sum
      intro j hj
      exact (doubling_polynomial_growth A non small j).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by have := mem_range.mp hj;omega) _))
    _=_ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,pow_succ'];ring

theorem grid_collision {s B : ℕ} (A : Finset G) (x : Fin s → G) (inside : ∀ i,x i∈A)
    (small : ((range (s*B+1)).biUnion (fun j => j • A)).card<(B+1)^s) :
    ∃ u v : Fin s → Fin (B+1),u≠v ∧ ∑ i,(u i).val • x i=∑ i,(v i).val • x i := by
  classical
  let W := (range (s*B+1)).biUnion (fun j => j • A)
  have member (a : Fin s → Fin (B+1)) : (∑ i,(a i).val • x i)∈W := by
    have total : (∑ i,(a i).val)≤s*B := calc
      _≤∑ _ : Fin s,B := sum_le_sum fun i _ => Nat.le_of_lt_succ (a i).isLt
      _=_ := by simp
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le total),?_⟩
    have build (S : Finset (Fin s)) : (∑ i∈S,(a i).val • x i)∈(∑ i∈S,(a i).val) • A := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S ni ih =>
        rw [sum_insert ni,sum_insert ni,add_nsmul]
        exact add_mem_add (nsmul_mem_nsmul (inside i)) ih
    exact build univ
  let enc (a : Fin s → Fin (B+1)) : W := ⟨_,member a⟩
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc (by
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using small)
  exact ⟨u,v,ne,congrArg Subtype.val eq⟩

#print axioms truncated_growth
#print axioms grid_collision
end
end Erdos478.MultiplicativeErasures
