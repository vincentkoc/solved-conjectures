import Green51ConditionalRootSpectrum
import Green51SmallerFibreSpectrum

/-! # Forced exceptional products coming from small prime factors -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Filter Finset Green51PrimeTupleSpectra Green51FullDivisorSpectra Green51PossibleRootFibres Green51NestedRootSizes
open scoped Classical BigOperators Pointwise

theorem forbidden_split {r s d : ℕ} (sp : 2≤ s) (dp : 2≤d) (no : ¬ Allowed s) :
    ¬ Captures r (s*d) := by
  intro good
  obtain ⟨n,B,u,_,_,nz,hole,sz,_,all⟩ := good.1
  obtain ⟨A,sq,ct,lc,_⟩ := split_root nz hole (all s d sz.symm)
  have strict : A.card < B.card+1 := by
    rw [ct,sz]
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le sp
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le dp
    rw [hi,hj]
    nlinarith only [Nat.zero_le (i*j)]
  exact no (lc ▸ (root_factors nz hole sq strict).1)

theorem even_fails {r k : ℕ} (mid : 4≤k) (even : 2∣k) : ¬ Captures r k := by
  obtain ⟨d,eq⟩ := even
  have dp : 2≤d := by omega
  rw [eq]
  exact forbidden_split (by decide) dp (by norm_num [Allowed])

theorem double_column (r X : ℕ) :
    (eligible r (X/2)).card ≤ (failed (r+1) X).card+4 := by
  let U := eligible r (X/2)
  let V := U.filter (fun k => 4≤k)
  have bad : V.card ≤ (failed (r+1) X).card := by
    apply card_le_card_of_injOn (fun k => 2*k)
    · intro k hk
      obtain ⟨m,large⟩ := mem_filter.mp hk
      obtain ⟨lo,cap⟩ := mem_filter.mp m
      have ct := cap.2.2.1
      have cp := Nat.prime_two.coprime_iff_not_dvd.mpr (fun dv => even_fails large dv cap)
      have kp : k ≠ 0 := by omega
      have range : 2*k≤X := by simpa [mul_comm] using (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (Nat.le_of_lt_succ (mem_range.mp lo))
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le range), (Nat.squarefree_mul cp).mpr ⟨Nat.prime_two.squarefree,cap.2.1⟩,?_,?_⟩
      · have dis := (Nat.disjoint_primeFactors (by decide : 2≠0) kp).mpr cp
        rw [cp.primeFactors_mul,card_union_of_disjoint dis,ct]
        simp [Nat.prime_two, Nat.add_comm]
      · change ¬ Captures (r+1) (2*k)
        exact even_fails (by omega) (dvd_mul_right ..)
    · intro a _ b _ eq
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq
  have inc : U ⊆ V ∪ range 4 := by
    intro k h
    by_cases mid : 4≤k
    · exact mem_union_left _ (mem_filter.mpr ⟨h,mid⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have card := (card_le_card inc).trans (card_union_le ..)
  rw [card_range] at card
  change U.card ≤ _
  omega

theorem prime_doubles (X : ℕ) :
    (X/2).primeCounting ≤ (failed 2 X).card+14 := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  have inc : (X/2).primesLE ⊆ eligible 1 (X/2) ∪ range 10 := by
    intro p h
    obtain ⟨ub,pp⟩ := Nat.mem_primesLE.mp h
    by_cases large : 10≤p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),stratum_prime pp large⟩)
    · exact mem_union_right _ (mem_range.mpr (by omega))
  have bound := (card_le_card inc).trans (card_union_le ..)
  have double : (eligible 1 (X/2)).card ≤ (failed 2 X).card+4 := double_column 1 X
  rw [card_range] at bound
  omega

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.forbidden_split
#print axioms Green51OrdinaryPrimeSpectra.even_fails
#print axioms Green51OrdinaryPrimeSpectra.double_column
#print axioms Green51OrdinaryPrimeSpectra.prime_doubles
