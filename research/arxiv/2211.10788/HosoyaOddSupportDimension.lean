import Mathlib

/-! A family with no nonempty square subproduct needs at least its cardinality
in distinct primes with odd valuation. -/
namespace Arxiv.«2211.10788».MirroredSquareClasses
open Finset
open scoped Classical
noncomputable section

def oddFactors (m : ℕ) := m.primeFactors.filter (fun p => Odd (m.factorization p))

theorem odd_iff_mem (p m : ℕ) : Odd (m.factorization p) ↔ p ∈ oddFactors m := by
  refine ⟨fun h => mem_filter.mpr ⟨?_,h⟩,fun h => (mem_filter.mp h).2⟩
  change p ∈ m.factorization.support
  exact Finsupp.mem_support_iff.mpr (fun z => by rw [z] at h;exact (by decide : ¬ Odd 0) h)

theorem square_of_even {m : ℕ} (mn : m≠0) (all : ∀ p, Even (m.factorization p)) : IsSquare m := by
  let y := ∏ p ∈ m.primeFactors,p^(m.factorization p/2)
  refine ⟨y,?_⟩
  have eq := Nat.prod_factorization_pow_eq_self mn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at eq
  dsimp only [y]
  rw [←sq,←Finset.prod_pow]
  apply eq.symm.trans
  apply Finset.prod_congr rfl
  intro p _
  rw [←pow_mul]
  have h := (Nat.even_iff.mp (all p))
  congr 1
  omega

def oddBank (A : Finset ℕ) (f : ℕ → ℕ) := A.biUnion (fun i => oddFactors (f i))
def pattern (A T : Finset ℕ) (f : ℕ → ℕ) := (oddBank A f).filter (fun p => Odd (∑ i ∈ T,(f i).factorization p))

theorem parity_outside {A T : Finset ℕ} {f : ℕ → ℕ} {p : ℕ} (sub : T ⊆ A) (out : p ∉ oddBank A f) :
    Even (∑ i ∈ T,(f i).factorization p) := by
  apply Finset.even_sum
  intro i mem
  apply Nat.not_odd_iff_even.mp
  exact fun h => out (mem_biUnion.mpr ⟨i,sub mem,(odd_iff_mem p (f i)).mp h⟩)

theorem parity_injective {A : Finset ℕ} {f : ℕ → ℕ} (pos : ∀ i ∈ A,0 < f i)
    (indep : ∀ B ⊆ A, B.Nonempty → ¬ IsSquare (∏ i ∈ B,f i)) :
    Set.InjOn (fun T => pattern A T f) (A.powerset:Set (Finset ℕ)) := by
  intro T t S s eq
  have tA := mem_powerset.mp t
  have sA := mem_powerset.mp s
  by_contra ne
  let D := (T \ S) ∪ (S \ T)
  have sub : D⊆A := union_subset ((sdiff_subset).trans tA) ((sdiff_subset).trans sA)
  have non : D.Nonempty := by
    by_contra h
    apply ne
    ext i
    constructor
    · intro hi
      by_contra no
      exact h ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨hi,no⟩)⟩
    · intro hi
      by_contra no
      exact h ⟨i,mem_union_right _ (mem_sdiff.mpr ⟨hi,no⟩)⟩
  apply indep D sub non
  apply square_of_even (Finset.prod_ne_zero_iff.mpr (fun i h => (pos i (sub h)).ne'))
  intro p
  let e := fun i => (f i).factorization p
  have same : Odd (∑ i ∈ T,e i) ↔ Odd (∑ i ∈ S,e i) := by
    by_cases pin : p ∈ oddBank A f
    · have h : p ∈ pattern A T f ↔ p ∈ pattern A S f := by
        change pattern A T f = pattern A S f at eq
        rw [eq]
      simpa only [pattern,mem_filter,pin,true_and] using h
    · exact iff_of_false (Nat.not_odd_iff_even.mpr (parity_outside tA pin)) (Nat.not_odd_iff_even.mpr (parity_outside sA pin))
  have tcut := Finset.sum_inter_add_sum_sdiff T S e
  have scut := Finset.sum_inter_add_sum_sdiff S T e
  rw [inter_comm S T] at scut
  have dis : Disjoint (T \ S) (S \ T) := disjoint_left.mpr (fun i h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)
  rw [Nat.factorization_prod_apply (fun i h => (pos i (sub h)).ne')]
  change Even (∑ i ∈ (T \ S) ∪ (S \ T),e i)
  rw [sum_union dis,Nat.even_iff]
  rw [Nat.odd_iff,Nat.odd_iff] at same
  omega

theorem odd_prime_count {A : Finset ℕ} {f : ℕ → ℕ} (pos : ∀ i ∈ A,0 < f i)
    (indep : ∀ B ⊆ A, B.Nonempty → ¬ IsSquare (∏ i ∈ B,f i)) : A.card ≤ (oddBank A f).card := by
  have card : A.powerset.card ≤ (oddBank A f).powerset.card := Finset.card_le_card_of_injOn
    (fun T => pattern A T f) (fun _ _ => mem_powerset.mpr (filter_subset _ _)) (parity_injective pos indep)
  rw [Finset.card_powerset,Finset.card_powerset] at card
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp card

#print axioms odd_prime_count
end
end Arxiv.«2211.10788».MirroredSquareClasses
