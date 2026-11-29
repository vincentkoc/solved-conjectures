import Green33CrossDilationContradiction
import Green33CubicQuotientAtSix
import Green33AbelianDeficitOrders

/-! At the orders corresponding to two surplus unordered pairs, sufficiently
large odd label budgets fail in every abelian group. The same exclusion holds
at even budgets outside two residue classes modulo fifteen. -/
namespace Green33CrossDilation
open Finset Green33DilatedProfile Green33FifthDeficit Green33TernaryDeficit
open Green33ReflectionRigidity
open scoped Pointwise Classical

private theorem odd_order_at_two (k q:ℕ) (size:k^2=2*q+2+k%2):q.Coprime 2:=by
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
  intro even
  have mod4:=congrArg (fun v:ℕ=>v%4) size
  have square:k^2%4=(k%4)*(k%4)%4:=by rw [pow_two,Nat.mul_mod]
  change k^2%4=(2*q+2+k%2)%4 at mod4
  rw [square] at mod4
  have small:=Nat.mod_lt k (by decide:0<4)
  interval_cases k%4 <;> omega

theorem two_surplus_budget :
    ∃ K:ℕ,∀ k≥K,(k%2=0 → k%15≠9 ∧ k%15≠11) →
      ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      k^2=2*Fintype.card G+2+k%2 → ∀ D:Finset G,D+D=univ → k<D.card := by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  obtain ⟨K',six⟩:=abelian_budget_sixth
  refine ⟨max (max K K') (10^30),?_⟩
  intro k big regular G _ _ _ size D full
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
    · nlinarith only [h,size,bound,show 4≤D.card by omega,Nat.mod_lt k (by decide:0<2)]
  have phase:k%3≠1:=by
    intro ph
    have h:=six k (by omega) ph G D small full
    have ex:k^2-2*Fintype.card G+6≤9:=by omega
    have p:=Nat.pow_le_pow_left ex 6
    omega
  have cop:(Nat.card G).Coprime 2:=by simpa only [Nat.card_eq_fintype_card] using odd_order_at_two k _ size
  have bij:Function.Bijective (twice:G→G):=by simpa only [twice,two_nsmul] using cop.nsmul_right_bijective
  obtain ⟨c,st⟩:=reflect 3 G D (by omega) full (by rw [eq];omega)
  obtain ⟨A,card,center,all⟩:=centered_translate D c st full bij.2
  have ak:A.card=k:=card.trans eq
  by_cases exc:k%2=1 ∧ k%15=6
  · exact quotient_at_six A center all bij.1 (by omega) (by rw [ak];omega) (by omega)
  · apply certified_class_excluded A center all bij (by omega) (by simpa only [ak] using size)
    rw [ak];simp only [eligible,decide_eq_true_eq]
    have mod3:2*(k%15)%3≤1:=by omega
    exact ⟨mod3,by by_cases p:k%2=0 <;> grind⟩

/-- In degree at most 2m, diameter at most two cannot cover the abelian
Cayley--Moore order minus two for large m. The generators may be directed. -/
theorem even_degree_defect_two :
    ∃ M:ℕ,∀ m≥M,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G+1=2*m^2+2*m → ∀ S:Finset G,S.card≤2*m →
      insert 0 S+insert 0 S≠univ := by
  obtain ⟨K,h⟩:=two_surplus_budget
  refine ⟨K,?_⟩
  intro m big G _ _ _ size S small full
  have ord:(2*m+1)^2=2*Fintype.card G+2+(2*m+1)%2:=by
    rw [show (2*m+1)%2=1 by omega];nlinarith only [size]
  have high:=h (2*m+1) (by omega) (by omega) G ord (insert 0 S) full
  have cap:=card_insert_le (0:G) S
  omega

#print axioms two_surplus_budget
#print axioms even_degree_defect_two
end Green33CrossDilation
