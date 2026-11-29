import Green51SemiprimeRemainder
import Green51ExceptionalSemiprimeCounts

/-! # Comparable prime pairs force failures outside all four columns -/

open scoped Pointwise

namespace Green51SemiprimeReadouts

open Finset Green51OrdinaryPrimeSpectra Green51PrimeTupleSpectra Green51FullDivisorSpectra
open Green51RootSizeSieve Green51NestedRootSizes
open scoped Classical

theorem comparable_fails {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (le : p≤q) (hi : q≤3*p) :
    ¬ Captures 2 (p*q) := by
  intro cap
  obtain ⟨n,B,u,_,_,nz,hole,sz,_,all⟩ := cap.1
  obtain ⟨A,sq,ct,_,_⟩ := split_root nz hole (all p q sz.symm)
  apply comparable_exception pp qp le hi
  refine ⟨n,B,u,A,sz,nz,hole,sq,?_⟩
  rw [ct]
  obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le pp.two_le
  obtain ⟨j,eq'⟩ := Nat.exists_eq_add_of_le qp.two_le
  rw [eq,eq']
  nlinarith only [Nat.zero_le (i*j)]

theorem beyond_columns {p q X : ℕ} (pp : p.Prime) (qp : q.Prime) (big : 9<p) (ord : p≤q) :
    p*q∉columns X := by
  intro mem
  obtain ⟨s,hs,cell⟩ := mem_biUnion.mp mem
  obtain ⟨a,ha,eq⟩ := mem_image.mp cell
  exact outside_columns pp qp big ord (X:=X) (mem_biUnion.mpr
    ⟨s,(forbidden_column hs).2.1,mem_image.mpr ⟨a,(mem_filter.mp ha).1,eq⟩⟩)

theorem ordered_injective {p q x y : ℕ} (pp : p.Prime) (qp : q.Prime)
    (xp : x.Prime) (yp : y.Prime) (ord : p<q) (ord' : x<y) (eq : p*q=x*y) : p=x ∧ q=y := by
  rcases prime_factor_pair xp yp pp.one_lt qp.one_lt eq with hit|⟨h,j⟩
  · exact hit
  · omega

theorem interval_facts {p a b : ℕ} (h : p∈primeInterval a b) : p.Prime ∧ a<p ∧ p≤b := by
  obtain ⟨ub,no⟩ := mem_sdiff.mp h
  obtain ⟨le,pp⟩ := Nat.mem_primesLE.mp ub
  exact ⟨pp,lt_of_not_ge (fun bad => no (Nat.mem_primesLE.mpr ⟨bad,pp⟩)),le⟩

theorem pair_lower {X Y : ℕ} (floor : Y^2≤X) (big : 30≤Y) :
    ((Y/2).primeCounting-(Y/3).primeCounting) * (Y.primeCounting-(Y/2).primeCounting) ≤
      (remainder X).card := by
  let L := primeInterval (Y/3) (Y/2)
  let R := primeInterval (Y/2) Y
  have inc : (L ×ˢ R).card ≤ (remainder X).card := by
    apply card_le_card_of_injOn (fun z : ℕ×ℕ => z.1*z.2)
    · rintro ⟨p,q⟩ h
      obtain ⟨left,right⟩ := mem_product.mp h
      obtain ⟨pp,lo,hi⟩ := interval_facts (show p∈primeInterval (Y/3) (Y/2) from left)
      obtain ⟨qp,gt,ub⟩ := interval_facts (show q∈primeInterval (Y/2) Y from right)
      have range := (Nat.mul_le_mul (show p≤Y by omega) ub).trans (by simpa [pow_two] using floor)
      obtain ⟨sf,ct⟩ := distinct_product pp qp (by omega)
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le range),sf,ct,
        comparable_fails pp qp (by omega) (by omega)⟩,beyond_columns pp qp (by omega) (by omega)⟩
    · rintro ⟨p,q⟩ h ⟨x,y⟩ h' eq
      obtain ⟨hl,hr⟩ := mem_product.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp h'
      have a := interval_facts (show p∈primeInterval (Y/3) (Y/2) from hl)
      have b := interval_facts (show q∈primeInterval (Y/2) Y from hr)
      have a' := interval_facts (show x∈primeInterval (Y/3) (Y/2) from hx)
      have b' := interval_facts (show y∈primeInterval (Y/2) Y from hy)
      have pair := ordered_injective a.1 b.1 a'.1 b'.1 (by omega) (by omega) eq
      exact Prod.ext pair.1 pair.2
  simpa [L,R,card_product,primeInterval_card _ _ (show Y/3≤Y/2 by omega),
    primeInterval_card _ _ (show Y/2≤Y by omega)] using inc

end Green51SemiprimeReadouts

#print axioms Green51SemiprimeReadouts.comparable_fails
#print axioms Green51SemiprimeReadouts.beyond_columns
#print axioms Green51SemiprimeReadouts.ordered_injective
#print axioms Green51SemiprimeReadouts.interval_facts
#print axioms Green51SemiprimeReadouts.pair_lower
