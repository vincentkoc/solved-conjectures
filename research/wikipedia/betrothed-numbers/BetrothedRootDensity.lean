import BetrothedPrimeFactorHits
import BetrothedSquareDivisorTails
import BetrothedAvoidingPrimes

/-! Two finite sieves for the possible square roots of same-parity endpoints. -/
namespace BetrothedNumbers.ParitySieve

open Finset Filter Green33OrderSieve

def rootCandidate (a : ℕ) : Prop :=
  0<a ∧ ∃ d n : ℕ, (d=1 ∨ d=2) ∧ IsBetrothed (d*a^2) n ∧ (Even (d*a^2) ↔ Even n)

theorem fixed_prime_rare {p : ℕ} (prime : p.Prime) (residue : p%24=7) :
    Rare (fun a => rootCandidate a ∧ p∣a) := by
  classical
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨r,unit,cube⟩ := cubic_class p prime (by omega)
  intro ε pos
  obtain ⟨D,big,tail⟩ := square_reciprocal_cutoff (ε:=ε/2) (by positivity)
  have ur : IsUnit (r.val:ZMod p) := by simpa using unit
  obtain ⟨S,ok,thin⟩ := sparse_period_above r.val D ur (δ:=ε/4) (by positivity)
  have avoid := avoid_bound S (fun q hq => (ok q hq).1) (by positivity : 0<ε/4) thin
  filter_upwards [avoid] with N small
  let bad := fun a : ℕ => a≠0 ∧ ∃ q∈S,q^2∣a
  have cover := cover_bound (P:=fun a => rootCandidate a ∧ p∣a)
    (A:=fun a => ∀ q∈S,¬q∣a) (B:=bad) (by
      rintro a ⟨⟨posA,d,n,hd,pair,par⟩,pa⟩
      by_cases hit : ∃ q∈S,q∣a
      · obtain ⟨q,hq,qa⟩ := hit
        obtain ⟨qp,cl,gt⟩ := ok q hq
        have eq : (q : ZMod p)=r := by
          simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr cl
        exact Or.inr ⟨posA.ne',q,hq,incompatible_factors pair par rfl hd prime (by omega) pa qp
          (by omega) (by rwa [eq]) qa⟩
      · exact Or.inl (fun q hq qa => hit ⟨q,hq,qa⟩)) N
  have counts := Nat.cast_le (α:=ℝ).mpr cover
  push_cast at counts
  have sq : ((sample bad N).card:ℝ) ≤ (N:ℝ)*(ε/2) :=
    (square_hits_count S N).trans (mul_le_mul_of_nonneg_left (tail S (fun q hq => (ok q hq).2.2)) (Nat.cast_nonneg N))
  linarith

theorem root_rare : Rare rootCandidate := by
  classical
  intro ε pos
  have unit : IsUnit (7 : ZMod 24) := by decide
  obtain ⟨S,ok,thin⟩ := sparse_period_class (M:=24) 7 unit (δ:=ε/4) (by positivity)
  have few := rare_finite S (fun p a => rootCandidate a ∧ p∣a) (fun p hp =>
    fixed_prime_rare (ok p hp).1 ((ok p hp).2 : p%24=7))
  have avoid := avoid_bound S (fun p hp => (ok p hp).1) (by positivity : 0<ε/4) thin
  filter_upwards [avoid,few (ε/2) (by positivity)] with N havoid hfew
  have cover := cover_bound (P:=rootCandidate) (A:=fun a => ∀ p∈S,¬p∣a)
    (B:=fun a => ∃ p∈S,rootCandidate a ∧ p∣a) (by
      intro a ha
      by_cases hits : ∃ p∈S,p∣a
      · obtain ⟨p,hp,pa⟩ := hits
        exact Or.inr ⟨p,hp,ha,pa⟩
      · exact Or.inl (fun p hp pa => hits ⟨p,hp,pa⟩)) N
  have counts := Nat.cast_le (α:=ℝ).mpr cover
  push_cast at counts
  linarith

#print axioms BetrothedNumbers.ParitySieve.fixed_prime_rare
#print axioms BetrothedNumbers.ParitySieve.root_rare

end BetrothedNumbers.ParitySieve
