import HosoyaMixedWindowSquareRank

/-! Distinct prime witnesses for mixed windows, with at most three unmatched sites. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open Finset Filter MirroredSquareClasses
open scoped Classical
noncomputable section

theorem mixed_prime_matching (A : Finset Site) :
    ∀ᶠ n in atTop, ∃ q : A → ℕ ⊕ Fin 3, Function.Injective q ∧
      ∀ i : A, ∀ p : ℕ, q i=Sum.inl p → p.Prime ∧ Odd ((entry n i).factorization p) := by
  have all := (eventually_all_finset A.powerset).mpr
    (fun B (_ : B∈A.powerset) => odd_prime_rank B)
  filter_upwards [all] with n hn
  let choices (i : A) := (oddFactors (entry n i)).disjSum (univ : Finset (Fin 3))
  obtain ⟨q,inj,hit⟩ : ∃ q : A → ℕ ⊕ Fin 3, Function.Injective q ∧ ∀ i, q i∈choices i := by
    apply (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp
    intro S
    by_cases non : S.Nonempty
    · obtain ⟨k,hk⟩ := non
      let B := S.image (fun i : A => (i:Site))
      have sub : B⊆A := by intro i hi;obtain ⟨j,_,rfl⟩ := mem_image.mp hi;exact j.property
      have card : B.card=S.card := card_image_of_injective _ Subtype.val_injective
      have count := hn B (mem_powerset.mpr sub)
      have inc : (primeSites B n).disjSum (univ : Finset (Fin 3)) ⊆ S.biUnion choices := by
        intro x hx
        cases x with
        | inl p =>
          obtain ⟨j,hj,hp⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hx)
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
          exact mem_biUnion.mpr ⟨i,hi,inl_mem_disjSum.mpr hp⟩
        | inr v => exact mem_biUnion.mpr ⟨k,hk,inr_mem_disjSum.mpr (mem_univ _)⟩
      apply (card.symm.le.trans count).trans
      simpa using card_le_card inc
    · simp [not_nonempty_iff_eq_empty.mp non]
  refine ⟨q,inj,fun i p eq => ?_⟩
  have mem := hit i
  rw [eq] at mem
  have odd := inl_mem_disjSum.mp mem
  exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp odd).1,(odd_iff_mem _ _).mpr odd⟩

theorem one_side_rank (A : Finset Site) (s : HosoyaNeighbor) (side : ∀ i ∈ A,i.1=s) :
    ∀ᶠ n in atTop, A.card ≤ (primeSites A n).card+2 := by
  let j : Fin 3 := if s = .upper then 1 else 0
  have zero (i : Site) (hi : i∈A) : weight j i=0 := by
    rcases i with ⟨t,b⟩
    have h : t=s := side _ hi
    subst t
    cases s <;> simp [j,weight]
  have cap {T : Finset Site} (sub : T⊆A) : signature T ⊆ (univ : Finset (Fin 3)).erase j := by
    intro k hk
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    have odd := (mem_filter.mp hk).2
    change Odd (∑ i∈T,weight j i) at odd
    simpa [sum_eq_zero (fun i hi => zero i (sub hi))] using odd
  filter_upwards [joint_injective A] with n inj
  let J := (univ : Finset (Fin 3)).erase j
  have count : A.powerset.card ≤ ((primeSites A n).powerset ×ˢ J.powerset).card :=
    card_le_card_of_injOn _ (fun T h => mem_product.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      mem_powerset.mpr (cap (mem_powerset.mp h))⟩) inj
  have jc : J.card = 2 := by simp [J]
  rw [card_product,card_powerset,card_powerset,card_powerset,jc,←Nat.pow_add] at count
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp count

theorem early_mixed_square :
    HosoyaNeighbor.upper.value 1*HosoyaNeighbor.upper.value 5*
      HosoyaNeighbor.lower.value 1*HosoyaNeighbor.lower.value 3=180^2 := by decide

#print axioms mixed_prime_matching
#print axioms one_side_rank
#print axioms early_mixed_square
end
end Arxiv.«2211.10788».HosoyaMixedRank
