import Green33MooreRegularExclusion
import Green33MooreThirdExclusion
import Green33MooreFifthExclusion
import Green33DefectOneFiniteClassification

/-! Leung and Zhou's radius-two lattice Lee exclusion, in its finite abelian
group formulation, and the resulting unrestricted ordinary two-basis bound. -/
namespace Green33FiniteMoore
open Finset Green33ReflectionRigidity Green33FifthDeficit Green33TopOrders
open Green33EvenOrderDefect Green33CrossDilation
open scoped Classical Pointwise
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Leung and Zhou (2018 preprint, arXiv:1808.08520): the abelian Lee sphere
bound in dimension at least three admits no inverse-closed diameter-two cover
of the prescribed cardinality. -/
theorem lee_sphere_exclusion (m : ℕ) (big : 3 ≤ m) (order : Fintype.card G=2*m*(m+1)+1)
    (S : Finset G) (zero : 0∉S) (card : S.card=2*m) (inv : ∀ x∈S,-x∈S) :
    insert 0 S+insert 0 S ≠ univ := by
  intro full
  let D := insert 0 S
  have z : (0:G)∈D := mem_insert_self _ _
  have k : D.card=2*m+1 := by simp [D,zero,card]
  have odd : Odd (Fintype.card G) := ⟨m*(m+1),by rw [order];ring⟩
  have two : Function.Bijective (twice:G→G) := Green33FiniteDefectOne.double_bijective odd
  have st : reflectedPart D 0=D := by
    apply filter_eq_self.mpr
    intro x hx
    rw [zero_sub]
    rcases mem_insert.mp hx with rfl|xs
    · simpa using z
    · exact mem_insert_of_mem (inv x xs)
  have size : 2*Fintype.card G=D.card^2+1 := by rw [order,k];ring
  have parity : D.card%2=1 := by omega
  have profile := exact_profile D st full two.1 (by omega)
  have prof : exact D := by simpa only [exact,parity] using profile
  by_cases h3 : m%3=0
  · exact third_exclusion D m big k h3 z st prof two size
  by_cases h5 : m%5=0
  · exact fifth_exclusion D m big k h5 st prof two size
  exact regular_exclusion D m big k h3 h5 z st prof two size

/-- For every ordinary two-basis with at most 2m+1 labels, the finite
abelian order is at most 2m(m+1)-1 for m≥3. -/
theorem ordinary_order_bound (m : ℕ) (big : 3 ≤ m) (D : Finset G)
    (budget : D.card≤2*m+1) (full : D+D=univ) : Fintype.card G+1≤2*m*(m+1) :=
  Green33FiniteDefectOne.ordinary_upper_of_moore m big (lee_sphere_exclusion m big) D budget full

/-- A directed diameter-two abelian Cayley graph with at most 2m generators
has order at most 2m(m+1)-1 for every m≥3. -/
theorem directed_order_bound (m : ℕ) (big : 3 ≤ m) (S : Finset G)
    (budget : S.card≤2*m) (full : insert 0 S+insert 0 S=univ) : Fintype.card G+1≤2*m*(m+1) := by
  apply ordinary_order_bound m big (insert 0 S) _ full
  have h:=card_insert_le 0 S
  omega

#print axioms lee_sphere_exclusion
#print axioms ordinary_order_bound
#print axioms directed_order_bound
end Green33FiniteMoore
