import LemoinePrimeSupplyEstimate
import LemoineRepresentationSieve

/-! # The first moment over odd integers in a dyadic interval -/

open Finset Filter Real
namespace Lemoine.RepresentationCounts

def oddInterval (X : ℕ) := (Ioc X (2*X)).filter Odd

def balancedWitnesses (X n : ℕ) := (witnesses n).filter fun q ↦
  q ∈ dyadicPrimes (X/3) ∧ n-2*q ∈ dyadicPrimes (X/3)

theorem balanced_subset {X z : ℕ} (cut : z≤X/3) (n : ℕ) :
    balancedWitnesses X n ⊆ largeWitnesses n z := by
  intro q hq
  obtain ⟨w,first,second⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨w,cut.trans_lt (mem_Ioc.mp (mem_filter.mp first).1).1,
    cut.trans_lt (mem_Ioc.mp (mem_filter.mp second).1).1⟩

theorem balanced_rectangle (X : ℕ) (large : 2 ≤ X/3) :
    (dyadicPrimes (X/3)).card^2 ≤ ∑ n ∈ oddInterval X,(balancedWitnesses X n).card := by
  classical
  let m := X/3
  let P := dyadicPrimes m
  let code (v : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨v.1+2*v.2,v.2⟩
  have lower : (P ×ˢ P).card ≤ ((oddInterval X).sigma fun n ↦ balancedWitnesses X n).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨p,q⟩ h
      obtain ⟨hp,hq⟩ := mem_product.mp h
      obtain ⟨⟨pl,pu⟩,pr⟩ := (show (m<p ∧ p≤2*m) ∧ p.Prime by
        simpa only [P,dyadicPrimes,mem_filter,mem_Ioc] using hp)
      obtain ⟨⟨ql,qu⟩,qr⟩ := (show (m<q ∧ q≤2*m) ∧ q.Prime by
        simpa only [P,dyadicPrimes,mem_filter,mem_Ioc] using hq)
      have op := pr.odd_of_ne_two (by dsimp [m] at pl; omega)
      have sumOdd : Odd (p+2*q) := op.add_even (even_two_mul _)
      change (⟨p+2*q,q⟩ : Σ _ : ℕ, ℕ) ∈ (oddInterval X).sigma _
      apply mem_sigma.mpr
      change p+2*q ∈ oddInterval X ∧ q ∈ balancedWitnesses X (p+2*q)
      refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ?_,sumOdd⟩,
        mem_filter.mpr ⟨witness_iff.mpr ⟨p,pr,qr,rfl⟩,hq,?_⟩⟩
      · dsimp [m] at *; omega
      · simpa only [Nat.add_sub_cancel] using hp
    · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ eq
      have first : p+2*q=p'+2*q' := congrArg Sigma.fst eq
      have second : q=q' := congrArg (fun s : Σ _ : ℕ, ℕ ↦ s.2) eq
      congr 1; omega
  simpa only [card_product,card_sigma,pow_two] using lower

theorem dyadic_first_moment : ∀ᶠ X : ℕ in atTop,
    (X:ℝ)^2 ≤ 1024*(log (2*(X:ℝ)))^2 *
      ∑ n ∈ oddInterval X, ((balancedWitnesses X n).card:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp dyadic_prime_supply
  filter_upwards [eventually_ge_atTop (3*(N+4))] with X large
  let m := X/3
  let k := (dyadicPrimes m).card
  have ml : N ≤ m := by dsimp [m]; omega
  have m4 : 4 ≤ m := by dsimp [m]; omega
  have x4 : X ≤ 4*m := by dsimp [m]; omega
  have logs : log (2*(m:ℝ)) ≤ log (2*(X:ℝ)) := by
    have mr : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast m4
    apply log_le_log (by linarith : 0 < 2*(m:ℝ))
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.div_le_self X 3)
  have sup : (m:ℝ) ≤ 8*(k:ℝ)*log (2*(X:ℝ)) := (hN m ml).trans
    (mul_le_mul_of_nonneg_left logs (by positivity))
  have start : (X:ℝ) ≤ 32*k*log (2*(X:ℝ)) := by
    have : (X:ℝ) ≤ 4*m := by exact_mod_cast x4
    linarith
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) X) start 2
  have pairs : (k:ℝ)^2 ≤ ∑ n ∈ oddInterval X, ((balancedWitnesses X n).card:ℝ) :=
    by exact_mod_cast balanced_rectangle X (by dsimp [m] at m4; omega)
  calc
    _ ≤ _ := sq
    _ = 1024*(log (2*(X:ℝ)))^2*(k:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pairs (by positivity)

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.balanced_subset
#print axioms Lemoine.RepresentationCounts.balanced_rectangle
#print axioms Lemoine.RepresentationCounts.dyadic_first_moment
