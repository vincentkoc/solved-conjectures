import Green51SeparatedPrimeStrata

/-! # Checking complete divisor spectra from the spacings of the prime factors -/

open scoped Pointwise

namespace Green51FullDivisorSpectra

open Finset Green50Downsets Green51NestedRootSizes
open scoped Classical Pointwise

theorem separated_stratum (D : ℕ) (S : Finset ℕ) (ne : S.Nonempty) (cap : S.card≤D)
    (pr : ∀ p∈S, p.Prime ∧ 10≤p)
    (gap : ∀ p∈S, ∀ q∈S, p<q → 32*2^(D+1)*p^D≤q) :
    Stratum S.card (∏ p∈S, p) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let q := S.max' ne
    have hq : q∈S := max'_mem _ _
    let T := S.erase q
    have sub : T⊆S := erase_subset _ _
    have lt : T⊂S := erase_ssubset hq
    have ct : S.card=T.card+1 := (card_erase_add_one hq).symm
    have prod : (∏ p∈S, p)=(∏ p∈T, p)*q := (prod_erase_mul _ _ hq).symm
    rw [ct,prod]
    by_cases tn : T.Nonempty
    · have old := ih T lt tn (by omega) (fun p hp => pr p (sub hp))
        (fun p hp z hz => gap p (sub hp) z (sub hz))
      let p := T.max' tn
      have hp : p∈T := max'_mem _ _
      have pq : p<q := lt_of_le_of_ne (le_max' _ _ (sub hp)) (ne_of_mem_erase hp)
      have size : (∏ a∈T, a)≤p^T.card := by
        simpa only [prod_const] using (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i (hi : i∈T) => le_max' _ i hi) : (∏ i∈T, i)≤∏ _∈T, p)
      have first : 2^(T.card+1)≤2^(D+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
      have last : p^T.card≤p^D := Nat.pow_le_pow_right (by have := (pr p (sub hp)).2; omega) (by omega)
      apply stratum_step old (pr q hq).1
      calc
        32*(2^(T.card+1)*(∏ a∈T, a)) ≤ 32*(2^(D+1)*p^D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul first (size.trans last))
        _ ≤ q := by simpa [mul_assoc] using gap p (sub hp) q hq pq
    · have emp : T=∅ := not_nonempty_iff_eq_empty.mp tn
      simpa [emp] using stratum_prime (pr q hq).1 (pr q hq).2

theorem arithmetic_spectrum {S : Finset ℕ} (ne : S.Nonempty)
    (pr : ∀ p∈S, p.Prime ∧ 10≤p)
    (gap : ∀ p∈S, ∀ q∈S, p<q → 32*2^(S.card+1)*p^S.card≤q) :
    let k := ∏ p∈S, p
    ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n), u≠0 ∧ B+B=univ.erase u ∧
      B.card=k ∧ 2^n≤2^(S.card+1)*k ∧ rootSizes B=readouts k ∧ (rootSizes B).card=2^(S.card-1) := by
  dsimp only
  obtain ⟨⟨n,B,u,_,z,nz,hole,sz,room,all⟩,_,_,_,rds⟩ := separated_stratum S.card S ne le_rfl pr gap
  have vals := realize_readouts nz hole (card_pos.mpr ⟨0,z⟩) all
  rw [sz] at vals
  exact ⟨n,B,u,nz,hole,sz,room,vals,vals ▸ rds⟩

end Green51FullDivisorSpectra

#print axioms Green51FullDivisorSpectra.separated_stratum
#print axioms Green51FullDivisorSpectra.arithmetic_spectrum
