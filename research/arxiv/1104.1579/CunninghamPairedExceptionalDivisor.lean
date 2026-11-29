import CunninghamPairedWieferichLevels
import CunninghamPairedForcedLevels
import CunninghamPairedProductValuations
import CunninghamPairedGaps

/-! Local minimizers at nonprimitive primes and at failed prime-square lifts. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset

theorem level_zero_iff {m k x : ℕ} : levelHits m k x=0 ↔
    (∀ i<k,¬m∣firstKindTerm x i) ∧ (∀ i<k,¬m∣secondKindTerm x i) := by
  simp [levelHits,filter_eq_empty_iff]

theorem zero_of_multiple {m M k x : ℕ} (d : m∣M) (zero : levelHits m k x=0) :
    levelHits M k x=0 := by
  obtain ⟨a,b⟩ := level_zero_iff.mp zero
  exact level_zero_iff.mpr ⟨fun i hi h => a i hi (d.trans h),fun i hi h => b i hi (d.trans h)⟩

theorem zero_value {q k x : ℕ} (prime : q.Prime) (xp : 0<x) (zero : levelHits q k x=0) :
    (prefixProduct k x).factorization q=0 := by
  let B := prefixProduct k x
  have cap : prefixProduct k x<q^B :=
    (Nat.lt_two_pow_self (n:=B)).trans_le (Nat.pow_le_pow_left prime.two_le _)
  rw [prefix_valuation prime xp k cap]
  exact sum_eq_zero (fun e he => zero_of_multiple (dvd_pow_self q (by have := (mem_Ico.mp he).1;omega)) zero)

theorem nonprimitive_seed {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (short : orderOf (2:ZMod q)≠q-1) :
    ∃ x : ℕ, 0<x ∧ x.Coprime q ∧ ∀ k,levelHits q k x=0 := by
  let : Fact q.Prime := ⟨prime⟩
  have nots : q∉ArtinPrimitiveRootsConjecture.S 2 := fun h => short (by simpa using h.2)
  obtain ⟨a,ha⟩ := PairedGaps.local_nonprimitive 0 q prime odd nots
  let x := (a-1).val
  have inside : (x:ZMod q)=a-1 := ZMod.natCast_zmod_val _
  have nz : (x:ZMod q)≠0 := by
    intro z
    apply (ha 0).1
    rw [inside,sub_eq_zero] at z
    simp [z]
  have cp := (prime.coprime_iff_not_dvd.mpr ((ZMod.natCast_eq_zero_iff x q).not.mp nz)).symm
  have xp : 0 < x := Nat.pos_of_ne_zero (fun h => nz (by rw [h,Nat.cast_zero]))
  refine ⟨x,xp,cp,fun k => level_zero_iff.mpr ⟨fun i _ h => (ha i).1 ?_,fun i _ h => (ha i).2 ?_⟩⟩
  · rw [←ZMod.natCast_eq_zero_iff,first_mod,inside] at h
    linear_combination h
  · rw [←ZMod.natCast_eq_zero_iff,second_mod xp,inside] at h
    push_cast;linear_combination h

theorem flat_first_level {q : ℕ} (prime : q.Prime) (full : orderOf (2:ZMod q)=q-1) (k : ℕ) :
    levelHits q k (q+1)=k/(q-1) := by
  have eq : ((q+1:ℕ):ZMod q)=((1:ℕ):ZMod q) := by simp
  rw [level_congr (by omega : 0<q+1) (by decide : 0<1) eq,level_at_one prime.one_lt,full]

theorem flat_value {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (full : orderOf (2:ZMod q)=q-1) (flat : orderOf (2:ZMod (q^2))=q-1) (k : ℕ) :
    (prefixProduct k (q+1)).factorization q=k/(q-1) := by
  let B := prefixProduct k (q+1)+2
  have cap : prefixProduct k (q+1)<q^B := by
    have h := (Nat.lt_two_pow_self (n:=B)).trans_le (Nat.pow_le_pow_left prime.two_le _)
    exact lt_of_le_of_lt (by dsimp [B];omega) h
  rw [prefix_valuation prime (by omega) k cap,Finset.sum_eq_single 1,pow_one,flat_first_level prime full]
  · intro e he ne
    apply zero_of_multiple (pow_dvd_pow q (show 2≤e by have := (mem_Ico.mp he).1;omega))
    exact missed_square prime odd full flat k
  · intro absent
    exact False.elim (absent (mem_Ico.mpr ⟨le_rfl,by dsimp [B];omega⟩))

theorem flat_minimizer {q : ℕ} (prime : q.Prime) (odd : 2 < q)
    (full : orderOf (2:ZMod q)=q-1) (flat : orderOf (2:ZMod (q^2))=q-1)
    (k : ℕ) {x : ℕ} (xp : 0 < x) :
    (prefixProduct k (q+1)).factorization q≤(prefixProduct k x).factorization q := by
  apply valuation_le_of_levels prime (by omega) xp
  intro e ep
  rcases eq_or_lt_of_le (show 1≤e by omega) with h|h
  · subst e
    rw [pow_one,flat_first_level prime full]
    have lo := forced_level prime odd (by decide : 0<1) xp (by rw [pow_one,Nat.totient_prime prime];exact full) k
    simpa only [pow_one,Nat.totient_prime prime] using lo
  · rw [zero_of_multiple (pow_dvd_pow q (show 2≤e by omega)) (missed_square prime odd full flat k)]
    exact Nat.zero_le _

#print axioms nonprimitive_seed
#print axioms flat_value
#print axioms flat_minimizer
end CunninghamChain.PairedFixedDivisor
