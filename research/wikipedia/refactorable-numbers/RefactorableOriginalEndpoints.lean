import RefactorableThreeAdicLayers

/-! Transferring a root count to odd refactorable numbers and adjacent pairs. -/
namespace RefactorableNumber.SquareRootCount
open Finset

theorem odd_refactorable_square {n : ℕ} (odd : Odd n) (refa : n.IsRefactorable) :
    ∃ a : ℕ, n=a^2 := by
  have npos := refa.pos
  have exps (p : ℕ) (hp : p∈n.primeFactors) : 2 ∣ n.factorization p := by
    have fac : n.factorization p+1 ∣ n.divisors.card := by
      rw [Nat.card_divisors npos.ne']
      exact dvd_prod_of_mem (fun q => n.factorization q+1) hp
    have nod : ¬2∣n := by simpa only [← even_iff_two_dvd,Nat.not_even_iff_odd] using odd
    by_contra no
    have two : 2 ∣ n.factorization p+1 := by omega
    exact nod (two.trans (fac.trans refa.2))
  refine ⟨∏ p ∈ n.primeFactors,p^(n.factorization p/2),?_⟩
  rw [← prod_pow]
  calc
    n = ∏ p ∈ n.primeFactors,p^(n.factorization p) := Nat.prod_primeFactors_pow_factorization npos.ne'
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      rw [← pow_mul,Nat.div_mul_cancel (exps p hp)]

noncomputable def adjacentStarts (X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => n.IsRefactorable ∧ (n+1).IsRefactorable

noncomputable def oddRefactorables (X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => Odd n ∧ n.IsRefactorable

theorem odd_endpoint_count {X B : ℕ} (cap : X ≤ B^2) :
    (oddRefactorables X).card ≤ (roots B).card := by
  have sub : oddRefactorables X ⊆ (roots B).image (fun a => a^2) := by
    intro n h
    obtain ⟨bd,odd,refa⟩ := mem_filter.mp h
    obtain ⟨a,rfl⟩ := odd_refactorable_square odd refa
    have ab := (mem_Ioc.mp bd).2.trans cap
    have hn := refa.pos
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by nlinarith,by nlinarith⟩,refa⟩,rfl⟩
  exact (card_le_card sub).trans card_image_le

theorem adjacent_count {X B : ℕ} (cap : X+1 ≤ B^2) :
    (adjacentStarts X).card ≤ 2*(roots B).card := by
  let S := oddRefactorables (X+1)
  have sub : adjacentStarts X ⊆ S ∪ S.image (fun n => n-1) := by
    intro n hn
    obtain ⟨bd,l,r⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := mem_Ioc.mp bd
    rcases Nat.even_or_odd n with even|odd
    · have h : n+1∈S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,even.add_odd odd_one,r⟩
      exact mem_union_right _ (mem_image.mpr ⟨n+1,h,by omega⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos,by omega⟩,odd,l⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have h : (S.image (fun n => n-1)).card ≤ S.card := card_image_le
  have e : S.card ≤ (roots B).card := odd_endpoint_count cap
  omega

#print axioms RefactorableNumber.SquareRootCount.odd_refactorable_square
#print axioms RefactorableNumber.SquareRootCount.odd_endpoint_count
#print axioms RefactorableNumber.SquareRootCount.adjacent_count

end RefactorableNumber.SquareRootCount
