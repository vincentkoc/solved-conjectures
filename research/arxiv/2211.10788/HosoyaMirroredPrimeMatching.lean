import HosoyaPointwiseOddPrimeRank

/-! A distinct prime can be assigned to every mirror pair so that its valuation
is odd at exactly one of that pair's two endpoints. -/
namespace Arxiv.«2211.10788».MirroredSquareClasses
open Finset Filter
open scoped Classical
noncomputable section

theorem matching_of_independence {A : Finset ℕ} {f : ℕ → ℕ}
    (pos : ∀ i ∈ A, 0 < f i)
    (ind : ∀ B ⊆ A, B.Nonempty → ¬IsSquare (∏ i ∈ B,f i)) :
    ∃ q : A → ℕ, Function.Injective q ∧ ∀ h : A, q h ∈ oddFactors (f h.val) := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun h : A => oddFactors (f h))).mp
  intro B
  let V := B.image (fun h : A => (h:ℕ))
  have sub : V ⊆ A := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.property
  have count := odd_prime_count (A:=V) (f:=f) (fun i hi => pos i (sub hi))
    (fun S s => ind S (s.trans sub))
  have cv : V.card=B.card := card_image_of_injective _ Subtype.val_injective
  have bank : oddBank V f ⊆ B.biUnion (fun h : A => oddFactors (f h)) := by
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨i,hi,hp⟩
  exact cv.symm.le.trans (count.trans (card_le_card bank))

theorem eventually_matched_primes (s : HosoyaNeighbor) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ q : (Icc 1 H : Finset ℕ) → ℕ, Function.Injective q ∧
      ∀ h, (q h).Prime ∧ (Odd ((s.value (n+H-h.val)).factorization (q h)) ↔
        ¬Odd ((s.value (n+H+h.val)).factorization (q h))) := by
  filter_upwards [eventual_mirror_independence s H] with n ind
  have pos (i : ℕ) (_ : i ∈ Icc 1 H) : 0 < mirrorPair s H n i :=
    Nat.mul_pos (value_positive _ _) (value_positive _ _)
  obtain ⟨q,inj,hit⟩ := matching_of_independence pos ind
  refine ⟨q,inj,fun h => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (hit h)).1,?_⟩⟩
  have odd := (odd_iff_mem _ _).mpr (hit h)
  rw [mirrorPair,Nat.factorization_mul (value_positive _ _).ne' (value_positive _ _).ne',
    Finsupp.add_apply,Nat.odd_add,←Nat.not_odd_iff_even] at odd
  exact odd

#print axioms eventually_matched_primes
end
end Arxiv.«2211.10788».MirroredSquareClasses
