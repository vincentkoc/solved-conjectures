import Green33MooreRegularFifth
import Green33MooreSingularFifth
import Green33MooreExactProfile
import Green33EvenDegreeDefectOne
import Green33TwoSurplusOrders

/-! A uniform gap of three orders for every large odd label budget.
Adding zero specializes it to abelian Cayley diameter two. -/
namespace Green33TopOrders
open Finset Green33CrossDilation Green33FifthDeficit Green33TernaryDeficit Green33EvenOrderDefect
open Green33ReflectionRigidity
open scoped Classical Pointwise

theorem moore_odd_budget :
    ∃ K:ℕ,∀ k≥K,k%2=1 →
      ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      2*Fintype.card G=k^2+1 → ∀ D:Finset G,D+D=univ → k<D.card := by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  obtain ⟨K',six⟩:=abelian_budget_sixth
  refine ⟨max (max K K') (10^30),?_⟩
  intro k big odd G _ _ _ size D full
  by_contra! small
  have large:10^30≤k:=by omega
  have bound:=order_bound D full
  have eq:D.card=k:=by
    by_contra diff
    have h:=Nat.pow_le_pow_left (show D.card+1≤k by omega) 2
    by_cases tiny:D.card≤3
    · have t:=Nat.pow_le_pow_left tiny 2
      have l:=Nat.pow_le_pow_left (show 10≤k by omega) 2
      omega
    · nlinarith only [h,size,bound,show 4≤D.card by omega]
  have phase:k%3≠1:=by
    intro ph
    have h:=six k (by omega) ph G D small full
    have ex:k^2-2*Fintype.card G+6=6:=by omega
    rw [ex] at h;omega
  have sq:k^2%4=1:=by
    rw [pow_two,Nat.mul_mod]
    have sm:=Nat.mod_lt k (by decide:0<4)
    have cases:k%4=1 ∨ k%4=3:=by omega
    rcases cases with e|e <;> rw [e]
  have cop:(Nat.card G).Coprime 2:=by
    rw [Nat.card_eq_fintype_card]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  have two:Function.Bijective (twice:G→G):=by simpa only [twice,two_nsmul] using cop.nsmul_right_bijective
  obtain ⟨c,st⟩:=reflect 0 G D (by omega) full (by rw [eq];omega)
  obtain ⟨A,card,center,all⟩:=centered_translate D c st full two.2
  have ak:A.card=k:=card.trans eq
  have ao:A.card%2=1:=by omega
  have vol:2*Fintype.card G=A.card^2+1:=by rwa [ak]
  have prof:=exact_profile A center all two.1 (by omega)
  rw [ao] at prof
  by_cases fifth:A.card%5=1
  · exact singular_fifth_excluded A center (by omega) vol fifth two prof
  · exact regular_fifth_excluded A center all (by omega) vol (by omega) fifth two prof

/-- Every sufficiently large odd budget misses the top three orders,
uniformly in all ordinary full two-bases and all finite abelian groups. -/
theorem odd_budget_three_order_gap :
    ∃ K:ℕ,∀ k≥K,k%2=1 →
      ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D:Finset G),
      D.card≤k → D+D=univ → 2*Fintype.card G+5≤k^2 := by
  obtain ⟨a,zero⟩:=moore_odd_budget
  obtain ⟨b,one⟩:=one_surplus_budget
  obtain ⟨c,two⟩:=two_surplus_budget
  refine ⟨max (max a b) c,?_⟩
  intro k big odd G _ _ _ D small full
  have bound:=order_bound D full
  have cap:=Nat.pow_le_pow_left small 2
  have parity:k^2%2=1:=by rw [pow_two,Nat.mul_mod,odd]
  by_contra! high
  have choices:2*Fintype.card G=k^2+1 ∨ k^2=2*Fintype.card G+1 ∨ k^2=2*Fintype.card G+2+k%2:=by omega
  rcases choices with eq|eq|eq
  · have:=zero k (by omega) odd G eq D full;omega
  · have:=one k (by omega) odd G eq D full;omega
  · have:=two k (by omega) (by omega) G eq D full;omega

/-- Directed or undirected abelian Cayley diameter two with at most 2m
generators has order at most 2m²+2m−2 for all sufficiently large m. -/
theorem even_degree_three_order_gap :
    ∃ M:ℕ,∀ m≥M,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      ∀ S:Finset G,S.card≤2*m → insert 0 S+insert 0 S=univ →
      Fintype.card G+2≤2*m^2+2*m := by
  obtain ⟨K,h⟩:=odd_budget_three_order_gap
  refine ⟨K,?_⟩
  intro m big G _ _ _ S small full
  have cap:=card_insert_le (0:G) S
  have bd:=h (2*m+1) (by omega) (by omega) G (insert 0 S) (by omega) full
  nlinarith only [bd]

#print axioms moore_odd_budget
#print axioms odd_budget_three_order_gap
#print axioms even_degree_three_order_gap
end Green33TopOrders
