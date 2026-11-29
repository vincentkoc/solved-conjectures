import Green51LargePrimeHarmonic

/-! # Separating the largest prime from a squarefree candidate size -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Finset Green51PrimeTupleSpectra Green51FullDivisorSpectra
open scoped Classical BigOperators

theorem largest_fragment {r k : ℕ} (sf : Squarefree k) (ct : k.primeFactors.card = r+1) :
    ∃ a p : ℕ, a*p=k ∧ 0<a ∧ p.Prime ∧ Squarefree a ∧ a.primeFactors.card=r ∧
      (∀ q ∈ a.primeFactors, q < p) := by
  have non : k.primeFactors.Nonempty := card_pos.mp (by omega)
  let p := k.primeFactors.max' non
  have mem := max'_mem k.primeFactors non
  have hd := Nat.mem_primeFactors.mp mem
  obtain ⟨a,eq⟩ := hd.2.1
  have eq' : k = a*p := eq.trans (Nat.mul_comm ..)
  have ap : 0 < a := by
    by_contra h
    have : a=0 := by omega
    simp [eq',this] at sf
  have pair := (Nat.squarefree_mul_iff.mp (eq' ▸ sf))
  have hsf : Squarefree a := pair.2.1
  have cop : a.Coprime p := pair.1
  have unite : k.primeFactors = insert p a.primeFactors := by
    rw [eq',cop.primeFactors_mul,hd.1.primeFactors]
    simp [p]
  have absent : p ∉ a.primeFactors := fun h =>
    (hd.1.coprime_iff_not_dvd.mp cop.symm) (Nat.mem_primeFactors.mp h).2.1
  refine ⟨a,p,eq'.symm,ap,hd.1,hsf,?_,?_⟩
  · rw [unite,card_insert_of_notMem absent] at ct
    omega
  · intro q hq
    have ink : q ∈ k.primeFactors := unite ▸ mem_insert_of_mem hq
    exact lt_of_le_of_ne (le_max' _ q ink) (fun e => absent (e ▸ hq))

theorem bounded_keys {r k Y : ℕ} (sf : Squarefree k) (ct : k.primeFactors.card = r)
    (bound : ∀ p ∈ k.primeFactors, p ≤ Y) : k ≤ Y^r := by
  calc
    k = ∏ p ∈ k.primeFactors, p := (Nat.prod_primeFactors_of_squarefree sf).symm
    _ ≤ ∏ _ ∈ k.primeFactors, Y := prod_le_prod' bound
    _ = _ := by simp [ct]

theorem large_factor_or_small {r X Y k : ℕ} (mem : k ∈ failed (r+1) X) :
    k ≤ testCutoff r * (Y^r)^2 + Y^(r+1) ∨
      ∃ a p : ℕ, 0<a ∧ p.Prime ∧ Y≤p ∧ p≤X/a ∧ a*p=k ∧
        (a ∈ failed r X ∨ a ∈ roughPrefix r X Y) := by
  obtain ⟨m,sf,ct,bad⟩ := mem_filter.mp mem
  have kx := Nat.le_of_lt_succ (mem_range.mp m)
  obtain ⟨a,p,eq,ap,pp,asf,act,maximal⟩ := largest_fragment sf ct
  have ale : a≤X := (Nat.le_of_dvd (by rw [←eq]; exact Nat.mul_pos ap pp.pos) (eq ▸ dvd_mul_right a p)).trans kx
  have ple : p≤X/a := (Nat.le_div_iff_mul_le ap).mpr (by simpa [mul_comm] using eq.le.trans kx)
  by_cases yp : Y≤p
  · by_cases cap : Captures r a
    · by_cases hi : ∃ q ∈ a.primeFactors, Y≤q
      · exact Or.inr ⟨a,p,ap,pp,yp,ple,eq,Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),asf,act,hi⟩)⟩
      · have size := bounded_keys asf act (fun q h => le_of_lt (lt_of_not_ge (fun v => hi ⟨q,h,v⟩)))
        have gap : p ≤ testCutoff r*a := by
          by_contra h
          apply bad
          rw [←eq]
          apply stratum_step cap pp
          simpa [testCutoff,mul_assoc] using (le_of_lt (lt_of_not_ge h))
        left
        have qa := Nat.mul_le_mul size (gap.trans (Nat.mul_le_mul_left _ size))
        rw [←eq]
        nlinarith only [qa, Nat.zero_le (Y^(r+1))]
    · exact Or.inr ⟨a,p,ap,pp,yp,ple,eq,Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),asf,act,cap⟩)⟩
  · have bd := bounded_keys asf act (fun q h => (maximal q h).le.trans (le_of_not_ge yp))
    have both := Nat.mul_le_mul bd (le_of_not_ge yp)
    left
    rw [←eq,pow_succ Y r]
    omega

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.largest_fragment
#print axioms Green51OrdinaryPrimeSpectra.bounded_keys
#print axioms Green51OrdinaryPrimeSpectra.large_factor_or_small
