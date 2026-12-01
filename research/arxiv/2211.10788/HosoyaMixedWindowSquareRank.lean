import HosoyaNeutralSubproductTail
import HosoyaFiniteParityPatterns
import HosoyaOddSupportDimension

/-! The possible square relations inject into three parity bits, at each sufficiently late start. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open Finset Filter MirroredSquareClasses
noncomputable section
open scoped Classical

def entry (n : ℕ) (i : Site) : ℕ := i.1.value (i.2+n)

theorem entry_pos (n : ℕ) (i : Site) : 0<entry n i := by
  have pos (s : HosoyaNeighbor) (k : ℕ) : 0<s.value k := by
    induction k using Nat.twoStepInduction with
    | zero => cases s <;> decide
    | one => cases s <;> decide
    | more k h j => rw [s.value_step];omega
  exact pos _ _

def primeSites (A : Finset Site) (n : ℕ) := A.biUnion (fun i => oddFactors (entry n i))
def exponentAt (n p : ℕ) (i : Site) := (entry n i).factorization p
def primeCode (A : Finset Site) (n : ℕ) := parityCode (primeSites A n) (exponentAt n)
def signature (T : Finset Site) := parityCode univ weight T

theorem square_of_equal_primes {A T S : Finset Site} {n : ℕ} (tA : T⊆A) (sA : S⊆A)
    (same : primeCode A n T=primeCode A n S) : IsSquare (windowProduct (diffSites T S) n) := by
  have sub := diffSites_subset tA sA
  change IsSquare (∏ i∈diffSites T S,entry n i)
  apply square_of_even (prod_ne_zero_iff.mpr (fun i _ => (entry_pos n i).ne'))
  intro p
  rw [Nat.factorization_prod_apply (fun i _ => (entry_pos n i).ne')]
  by_cases pin : p∈primeSites A n
  · exact even_diff_of_code same pin
  · apply Finset.even_sum
    intro i hi
    apply Nat.not_odd_iff_even.mp
    exact fun odd => pin (mem_biUnion.mpr ⟨i,sub hi,(odd_iff_mem p (entry n i)).mp odd⟩)

theorem joint_injective (A : Finset Site) :
    ∀ᶠ n in atTop, Set.InjOn (fun T => (primeCode A n T,signature T)) (A.powerset : Set (Finset Site)) := by
  filter_upwards [all_neutral_tail A] with n tail
  intro T t S s eq
  by_contra ne
  have sub := diffSites_subset (mem_powerset.mp t) (mem_powerset.mp s)
  apply tail _ sub (diffSites_nonempty ne) (fun j => even_diff_of_code (congrArg Prod.snd eq) (mem_univ j))
  exact square_of_equal_primes (mem_powerset.mp t) (mem_powerset.mp s) (congrArg Prod.fst eq)

theorem square_code_empty (A T : Finset Site) (n : ℕ) (sq : IsSquare (windowProduct T n)) :
    primeCode A n T=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p h
  have odd := (mem_filter.mp h).2
  have all : (windowProduct T n).factorization p = ∑ i ∈ T,exponentAt n p i :=
    Nat.factorization_prod_apply (fun i _ => (entry_pos n i).ne')
  obtain ⟨y,hy⟩ := sq
  rw [←pow_two] at hy
  rw [hy,Nat.factorization_pow] at all
  change Odd (∑ i∈T,exponentAt n p i) at odd
  rw [←all] at odd
  simp only [Finsupp.smul_apply,smul_eq_mul,Nat.odd_iff] at odd
  omega

theorem signature_fiber_bound (A : Finset Site) :
    ∀ᶠ n in atTop, ∀ P : Finset ℕ, (A.powerset.filter (fun T => primeCode A n T=P)).card ≤ 8 := by
  filter_upwards [joint_injective A] with n inj
  intro P
  let B := A.powerset.filter (fun T => primeCode A n T=P)
  have comp : B.card ≤ (univ : Finset (Fin 3)).powerset.card :=
    card_le_card_of_injOn signature (fun _ _ => mem_powerset.mpr (subset_univ _)) (by
      intro T t S s same
      exact inj (mem_filter.mp t).1 (mem_filter.mp s).1
        (Prod.ext ((mem_filter.mp t).2.trans (mem_filter.mp s).2.symm) same))
  simpa [B] using comp

theorem square_subsets_bound (A : Finset Site) :
    ∀ᶠ n in atTop, (A.powerset.filter (fun T => IsSquare (windowProduct T n))).card ≤ 8 := by
  filter_upwards [signature_fiber_bound A] with n bound
  exact le_trans (card_le_card (fun T h => mem_filter.mpr ⟨(mem_filter.mp h).1,
    square_code_empty A T n (mem_filter.mp h).2⟩)) (bound ∅)

theorem odd_prime_rank (A : Finset Site) :
    ∀ᶠ n in atTop, A.card ≤ (primeSites A n).card+3 := by
  filter_upwards [joint_injective A] with n inj
  have count : A.powerset.card ≤ ((primeSites A n).powerset ×ˢ (univ : Finset (Fin 3)).powerset).card :=
    card_le_card_of_injOn _ (fun T _ => mem_product.mpr
      ⟨mem_powerset.mpr (filter_subset _ _),mem_powerset.mpr (subset_univ _)⟩) inj
  simp only [card_powerset,card_product,card_univ,Fintype.card_fin,←Nat.pow_add] at count
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp count

#print axioms joint_injective
#print axioms signature_fiber_bound
#print axioms square_subsets_bound
#print axioms odd_prime_rank
end
end Arxiv.«2211.10788».HosoyaMixedRank
