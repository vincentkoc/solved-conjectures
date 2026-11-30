import Green45MovedCutoff

/-! # A cutoff obstruction with an arbitrary fixed menu of small-prime switches -/

namespace Green45MovedAuxiliaryMenu

open Finset Filter Real Green45MovedResidueDebt Green45MovedCutoff
open scoped Topology

def Restriction (r D : ℕ) (b : ℝ) (N : ℕ) : Prop :=
  ∀ (a : ℕ → ℕ) (Y : ℕ), 0 < Y → Y ≤ N → Covers (r+2) N a →
    (∀ p ∈ D.primeFactors, ¬ a p ≡ 0 [MOD p]) →
    (∀ p ∈ N.primesLE, p ≤ Y → ¬ p ∣ D → a p ≡ 0 [MOD p]) →
    b*log (log N)^r ≤ log ((N:ℝ)/Y)

theorem uniform_dilations {r : ℕ} (rp : 0 < r) (M : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, 0 < D → D ≤ M → Restriction r D b N := by
  induction M with
  | zero => exact ⟨1,one_pos,.of_forall fun _ D dp dz => by omega⟩
  | succ M ih =>
    obtain ⟨v,vp,ev⟩ := ih
    obtain ⟨w,wp,ew⟩ := cutoff (Nat.succ_pos M) rp
    have tend := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    refine ⟨min v w,lt_min vp wp,?_⟩
    filter_upwards [ev,ew,tend.eventually_ge_atTop 0] with N old last positive D dp dm a Y yp yn cover av keep
    change 0 ≤ log (log N) at positive
    have pos := pow_nonneg positive r
    rcases Nat.eq_or_lt_of_le dm with eq | lt
    · subst D
      exact (mul_le_mul_of_nonneg_right (min_le_right ..) pos).trans (last a Y yp yn cover av keep)
    · exact (mul_le_mul_of_nonneg_right (min_le_left ..) pos).trans (old D dp (by omega) a Y yp yn cover av keep)

/-- The cover can freely choose which primes at most P change class, and can
choose different switches for every N. The intermediate zero block still costs
a logarithmic cutoff of order (log log N)^r. -/
theorem fixed_menu {r : ℕ} (rp : 0 < r) (P : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : ℕ → ℕ) (Y : ℕ),
      0 < Y → Y ≤ N → Covers (r+2) N a →
      (∀ p ∈ N.primesLE, P < p → p ≤ Y → a p ≡ 0 [MOD p]) →
      b*log (log N)^r ≤ log ((N:ℝ)/Y) := by
  obtain ⟨b,bp,ev⟩ := uniform_dilations rp (∏ p ∈ P.primesLE, p)
  refine ⟨b,bp,?_⟩
  filter_upwards [ev] with N bound a Y yp yn cover keep
  let E := P.primesLE.filter fun p => ¬ a p ≡ 0 [MOD p]
  let D := ∏ p ∈ E, p
  have prime : ∀ p ∈ E, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have dp : 0 < D := prod_pos fun p hp => (prime p hp).pos
  have subset : E ⊆ P.primesLE := filter_subset ..
  have dm : D ≤ ∏ p ∈ P.primesLE, p := prod_le_prod_of_subset_of_one_le subset
    (fun p _ => Nat.zero_le p) (fun p hp _ => (Nat.mem_primesLE.mp hp).2.pos)
  have fac : D.primeFactors = E := Nat.primeFactors_prod prime
  apply bound D dp dm a Y yp yn cover
  · intro p hp
    rw [fac] at hp
    exact (mem_filter.mp hp).2
  · intro p hp low nd
    by_cases high : P < p
    · exact keep p hp high low
    · by_contra sw
      have e : p ∈ E := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,(Nat.mem_primesLE.mp hp).2⟩,sw⟩
      exact nd (dvd_prod_of_mem (fun i => i) e)

end Green45MovedAuxiliaryMenu

#print axioms Green45MovedAuxiliaryMenu.Restriction
#print axioms Green45MovedAuxiliaryMenu.uniform_dilations
#print axioms Green45MovedAuxiliaryMenu.fixed_menu
