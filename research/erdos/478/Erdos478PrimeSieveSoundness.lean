import Erdos478PrimeSieveRefinement

/-! A prime admitted by at least one digit test has a doubly transitive
gap polynomial. Finite sieve refinements retain every uncertified unit. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial Finset BinaryGap
open scoped Classical
noncomputable section

def digitCertified (k : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ 5≤q ∧ q<k ∧ digitWitness q k

theorem certified_gap_pair_conjugacy {k : ℕ} (pk : k.Prime) (cert : digitCertified k)
    {a b c d : (rationalGap k).rootSet (rationalGap k).SplittingField}
    (hab : a≠b) (hcd : c≠d) :
    ∃ σ : (rationalGap k).SplittingField ≃ₐ[ℚ] (rationalGap k).SplittingField,
      σ (a:_)=(c:_) ∧ σ (b:_)=(d:_) := by
  obtain ⟨q,qp,large,less,w⟩ := cert
  let : Fact q.Prime := ⟨qp⟩
  exact digit_gap_pair_conjugacy large pk less w hab hcd

def survivorsSound {m : ℕ} (s : Finset (ZMod m)ˣ) : Prop :=
  ∀ k (hk : k.Coprime m), ZMod.unitOfCoprime k hk ∉ s → digitCertified k

theorem univ_survivors_sound (m : ℕ) [NeZero m] :
    survivorsSound (univ : Finset (ZMod m)ˣ) := by
  intro k hk outside
  exact (outside (mem_univ _)).elim

theorem lifted_survivors_sound {m n : ℕ} [NeZero m] [NeZero n] (h : m∣n)
    {s : Finset (ZMod m)ˣ} (sound : survivorsSound s) : survivorsSound (liftedClasses h s) := by
  intro k hk outside
  have hm := hk.coprime_dvd_right h
  apply sound k hm
  intro old
  apply outside
  unfold liftedClasses pulledClasses
  simpa only [mem_filter,mem_univ,true_and,lift_unit_nat h hk hm] using old

theorem prime_survivors_sound {M q : ℕ} [NeZero M] [hp : Fact q.Prime]
    (large : 5≤q) (cop : M.Coprime (q^2)) (four : 4∣M) (period : q-1∣M)
    {s : Finset (ZMod M)ˣ} (sound : survivorsSound s) : survivorsSound (primeRefinement cop s) := by
  classical
  intro k hk outside
  obtain ⟨hm,hn⟩ := Nat.coprime_mul_iff_right.mp hk
  let u := ZMod.unitOfCoprime k hm
  let v := ZMod.unitOfCoprime k hn
  by_cases old : u∈s
  · have hit : v∈digitPool q (classExponent u) := by
      by_contra miss
      apply outside
      apply (mem_prime_refinement cop s).mpr
      rw [crt_unit_nat cop hk hm hn]
      exact ⟨old,miss⟩
    obtain ⟨a,wa,eq⟩ := mem_map.mp hit
    change primeDigitUnit q a=v at eq
    have digit : k%q^2=primeDigitRep q a := by
      calc
        k%q^2=(v:ZMod (q^2)).val := by simp only [v,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
        _=primeDigitRep q a := by rw [←eq,digit_unit_val]
    have prev := class_exponent_mod hm
    obtain ⟨lt,w⟩ := digit_witness_of_residues wa (prev.of_dvd four) (prev.of_dvd period) digit
    exact ⟨q,hp.out,large,lt,w⟩
  · exact sound k hm old

#print axioms digitCertified
#print axioms certified_gap_pair_conjugacy
#print axioms survivorsSound
#print axioms univ_survivors_sound
#print axioms lifted_survivors_sound
#print axioms prime_survivors_sound
end
end Erdos478.PrimeLengthSieve
