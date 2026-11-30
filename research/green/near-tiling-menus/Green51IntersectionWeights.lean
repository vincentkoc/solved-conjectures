import Green39WeightedSubsetAverage

/-! # Bernoulli averages of representation weights -/

open scoped Pointwise

open Finset Green39WeightedSubsetAverage
namespace Green51NearTilingMenus
open scoped Classical

noncomputable def binomial_transform (p q : ℝ) (a : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j∈range (a+1),(a.choose j:ℝ)*(p^j*q^(a-j)*f j)

theorem restrict_average {G : Type*} [DecidableEq G] {p q : ℝ} (norm : p+q=1)
    (S E : Finset G) (F : Finset G → ℝ) :
    avg p q S (fun B => F (B∩E))=avg p q (S∩E) F := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | insert x S miss ih =>
    rw [avg_insert p q miss]
    by_cases inE : x∈E
    · rw [insert_inter_of_mem inE,avg_insert p q (fun h => miss (mem_inter.mp h).1)]
      simpa only [insert_inter_of_mem inE] using ih (fun B => q*F B+p*F (insert x B))
    · simp only [insert_inter_of_notMem inE,←add_mul,add_comm q p,norm,one_mul,ih]

theorem cardinal_average {G : Type*} (p q : ℝ) (E : Finset G) (f : ℕ → ℝ) :
    avg p q E (fun B => f B.card)=binomial_transform p q E.card f := by
  unfold avg binomial_transform
  rw [sum_powerset]
  apply sum_congr rfl
  intro j hj
  simpa only [nsmul_eq_mul] using sum_powersetCard j E (fun r => p^r*q^(E.card-r)*f r)

theorem intersection_average {G : Type*} [DecidableEq G] [Fintype G] {p q : ℝ} (norm : p+q=1)
    (E : Finset G) (f : ℕ → ℝ) :
    avg p q univ (fun B => f (B∩E).card)=binomial_transform p q E.card f := by
  simpa only [univ_inter,cardinal_average] using restrict_average norm univ E (fun B => f B.card)

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.binomial_transform
#print axioms Green51NearTilingMenus.restrict_average
#print axioms Green51NearTilingMenus.cardinal_average
#print axioms Green51NearTilingMenus.intersection_average
