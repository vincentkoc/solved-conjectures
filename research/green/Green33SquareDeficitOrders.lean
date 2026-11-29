import Green33AbelianQuadraticDeficit

/-! The same unrestricted abelian bound applies to size budgets and to
connection sets of directed or undirected Cayley graphs of diameter at most two. -/
namespace Green33QuadraticDeficit
open Finset Green33ReflectionRigidity
open scoped Pointwise Classical

theorem abelian_budget_square :
    ∃ K:ℕ,∀ k≥K,k%3=1 → ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D:Finset G),
      D.card≤k → D+D=univ → k≤(10^10)*(k^2-2*Fintype.card G+6)^2 := by
  obtain ⟨K,h⟩:=ordinary_abelian_quadratic_deficit
  refine ⟨max K 3,?_⟩
  intro k big phase G _ _ _ D small full
  by_cases eq:D.card=k
  · simpa only [eq] using h G D (by omega) full (by omega)
  have one:k-1+1=k:=by omega
  have sq:=Nat.pow_le_pow_left (show D.card≤k-1 by omega) 2
  have ord:=order_bound D full
  have floor:k+2*Fintype.card G≤k^2+6:=by
    nlinarith only [sq,ord,one,congrArg (fun n:ℕ=>n^2) one,Nat.zero_le (k-1)]
  let d:=k^2-2*Fintype.card G+6
  have kd:k≤d:=by dsimp only [d];omega
  have pow:d≤d^2:=by simpa using Nat.pow_le_pow_right (show 0<d by omega) (show 1≤2 by decide)
  change k≤(10^10)*d^2
  omega

/-- A budget d divisible by three may exceed the actual degree. The
coverage hypothesis includes walks of length zero, one or two. -/
theorem abelian_connection_square :
    ∃ K:ℕ,∀ d≥K,d%3=0 → ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (S:Finset G),
      S.card≤d → insert 0 S+insert 0 S=univ →
      d+1≤(10^10)*((d+1)^2-2*Fintype.card G+6)^2 := by
  obtain ⟨K,h⟩:=abelian_budget_square
  refine ⟨K,?_⟩
  intro d big phase G _ _ _ S size full
  exact h (d+1) (by omega) (by omega) G (insert 0 S)
    ((card_insert_le ..).trans (Nat.add_le_add_right size 1)) full

#print axioms abelian_budget_square
#print axioms abelian_connection_square
end Green33QuadraticDeficit
