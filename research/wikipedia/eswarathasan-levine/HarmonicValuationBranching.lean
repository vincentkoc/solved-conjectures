import HarmonicValuationLogDensity

/-! # Geometric decay of the logarithmic valuation tails -/

open Filter Finset
open scoped Topology Classical

namespace EswarathasanLevineConjecture.ValuationLevels

theorem adjacent_exclusion {p n : ℕ} (hp : p.Prime) (hn : n∈harmonicNumDivisibleSet p)
    (unit : ¬p ∣ n+1) : n+1∉harmonicNumDivisibleSet p := by
  intro hn'
  let : Fact p.Prime := ⟨hp⟩
  have h := (positive_iff_mem hp (show 0<n from hn.1)).mpr hn
  have h' := (positive_iff_mem hp (by omega : 0<n+1)).mpr hn'
  have eq : harmonic (n+1) + -harmonic n=((n+1:ℕ):ℚ)⁻¹ := by rw [harmonic_succ]; ring
  have ne : harmonic (n+1) + -harmonic n ≠ 0 := by rw [eq]; positivity
  have v := padicValRat.min_le_padicValRat_add (p:=p) ne
  rw [eq,padicValRat.neg,padicValRat.inv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd unit] at v
  omega

theorem prefix_branch_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (prefixes p (k+1)).card≤(prefixes p k).card*((p+1)/2) := by
  classical
  let s := prefixes p (k+1)
  let f := fun n : ℕ => (n/p,(n%p)/2)
  have info {n : ℕ} (hn : n∈s) : p^(k+1)≤n ∧ n<p^(k+1+1) ∧ n∈harmonicNumDivisibleSet p := by
    simpa only [s,prefixes,Finset.mem_filter,Finset.mem_Ico,and_assoc] using hn
  have maps : Set.MapsTo f s (↑((prefixes p k) ×ˢ Finset.range ((p+1)/2)) : Set (ℕ × ℕ)) := by
    intro n hn
    obtain ⟨lo,hi,jmem⟩ := info hn
    have l : p^k≤n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [pow_succ] using lo)
    have u : n/p<p^(k+1) := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [←pow_succ])
    have parent := prefix_threshold hp n 1 (by simpa using (pow_pos hp.pos k).trans_le l)
    have val := (positive_iff_mem hp ((pow_pos hp.pos _).trans_le lo)).mpr jmem
    have jparent : n/p∈harmonicNumDivisibleSet p := by
      simp only [pow_one,Nat.cast_one,sub_self] at parent
      exact parent.mp val.le
    apply Finset.mem_product.mpr
    constructor
    · simpa only [f,prefixes,Finset.mem_filter,Finset.mem_Ico] using And.intro (And.intro l u) jparent
    · have m := Nat.mod_lt n hp.pos
      exact Finset.mem_range.mpr (by dsimp [f]; omega)
  have inj : (s:Set ℕ).InjOn f := by
    intro a ha b hb eq
    obtain ⟨aa,bb⟩ := Prod.mk.inj eq
    have da := Nat.div_add_mod' a p
    have db := Nat.div_add_mod' b p
    have ma := Nat.mod_lt a hp.pos
    have mb := Nat.mod_lt b hp.pos
    rw [aa] at da
    have noab (n n' : ℕ) (h : n'=n+1) (hv : n%p+1<p)
        (hn : n∈s) (hn' : n'∈s) : False := by
      have unit : ¬p ∣ n+1 := by
        rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
        rw [Nat.mod_eq_of_lt hp.one_lt,Nat.mod_eq_of_lt hv]
        omega
      exact adjacent_exclusion hp (info hn).2.2 unit (h ▸ (info hn').2.2)
    by_contra ne
    have alt : a+1=b ∨ b+1=a := by omega
    rcases alt with ab|ba
    · exact noab a b ab.symm (by omega) ha hb
    · exact noab b a ba.symm (by omega) hb ha
  calc
    _ ≤ ((prefixes p k) ×ˢ Finset.range ((p+1)/2)).card := Finset.card_le_card_of_injOn f maps inj
    _ = _ := by simp

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.adjacent_exclusion
#print axioms EswarathasanLevineConjecture.ValuationLevels.prefix_branch_bound
