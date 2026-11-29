import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic
/-! Count a subset of an interval whose translate is coprime to a fixed period. -/
namespace Green33OrderSieve
open Finset
def period (S:Finset ℕ):ℕ := ∏ p∈S,p

theorem shifted_count (P K b:ℕ) (positive:0<P) (keep:ℕ→Prop) [DecidablePred keep]
    (shift:∀ m,keep m → P.Coprime (m+b)) :
    ((range K).filter keep).card≤(K/P+1)*P.totient := by
  classical

  let R:=range (K/P+1) ×ˢ ((range P).filter P.Coprime)
  have h:((range K).filter keep).card≤R.card := by
    apply card_le_card_of_injOn (fun m=>(m/P,(m+b)%P))
    · intro m hm
      obtain ⟨idx,no⟩:=mem_filter.mp hm
      have small:m/P≤K/P:=Nat.div_le_div_right (mem_range.mp idx).le
      have gcd := shift m no
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ positive),?_⟩⟩
      change Nat.gcd P ((m+b)%P)=1
      change Nat.gcd P (m+b)=1 at gcd
      exact (Nat.gcd_comm ..).trans ((Nat.gcd_rec P (m+b)).symm.trans gcd)
    · intro m _ n _ eq
      have quot:=congrArg Prod.fst eq
      have rem:=congrArg Prod.snd eq
      change m/P=n/P at quot
      change Nat.ModEq P (m+b) (n+b) at rem
      have same:m%P=n%P := Nat.ModEq.add_right_cancel' b rem
      have x:=Nat.mod_add_div m P
      have y:=Nat.mod_add_div n P
      rw [quot,same] at x
      omega
  simpa only [R,card_product,card_range,←Nat.totient_eq_card_coprime] using h

/-- Choose the unique simultaneous shift class needed by the finite sieve. -/
theorem coprime_shift (S:Finset ℕ) (prime:∀ p∈S,p.Prime) (v:ℕ→ℕ) (keep:ℕ→Prop)
    (exclude:∀ m,keep m → ∀ p∈S,(m:ZMod p)≠ -(v p:ℕ)) :
    ∃ b:ℕ,∀ m,keep m → (period S).Coprime (m+b) := by
  classical
  have cp:Set.Pairwise (S:Set ℕ) (fun p r=>Nat.Coprime p r) := by
    intro p hp r hr ne;exact (Nat.coprime_primes (prime _ hp) (prime _ hr)).mpr ne
  let crt:=Nat.chineseRemainderOfFinset v id S (fun p hp=>(prime p hp).ne_zero) cp
  refine ⟨crt.val,fun m keepM=>Nat.coprime_prod_left_iff.mpr ?_⟩
  intro p hp
  apply (prime p hp).coprime_iff_not_dvd.mpr
  intro dv
  apply exclude m keepM p hp
  have add:(m:ZMod p)+crt.val=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have eq:(crt.val:ZMod p)=v p := (ZMod.natCast_eq_natCast_iff ..).mpr (crt.property p hp)
  exact eq_neg_of_add_eq_zero_left (eq ▸ add)
#print axioms coprime_shift

#print axioms shifted_count
end Green33OrderSieve
