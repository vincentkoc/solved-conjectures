import Erdos478DyadicProfileRecovery

/-! Exact short-prefix survival probabilities identify factorial fiber
multiplicities on every prime interval, including the canonical interval. -/
namespace Erdos478.ProfileRecovery
open Finset FiberLogSurvival BirthdayBounds
open scoped Classical
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

omit [DecidableEq α] in
theorem late_count_zero (V : Finset α) (f : α → β) {k : ℕ} (late : V.card<k) :
    (collisionFree V f k).card=0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    _ ≤ (V.powersetCard k).card := card_le_card (filter_subset ..)
    _ = 0 := by rw [card_powersetCard,Nat.choose_eq_zero_of_lt late]

omit [DecidableEq α] [DecidableEq γ] in
theorem probability_counts (V : Finset α) (f : α → β) (W : Finset γ) (g : γ → δ)
    {N r : ℕ} (vs : V.card=N) (ws : W.card=N)
    (dataEq : ∀ k,k≤r → k≤N →
      ((collisionFree V f k).card:ℝ)/(N.choose k)=((collisionFree W g k).card:ℝ)/(N.choose k)) :
    ∀ k,k≤r → (collisionFree V f k).card=(collisionFree W g k).card := by
  intro k hk
  by_cases fit : k≤N
  · have denominator : (N.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos fit).ne'
    exact_mod_cast (div_left_inj' denominator).mp (dataEq k hk fit)
  · rw [late_count_zero V f (by omega),late_count_zero W g (by omega)]

theorem interval_histogram {p a N j : ℕ} (prime : p.Prime) (start : 0<a) (inside : a+N≤p)
    (pos : 0<N) (size : N≤2^(10*j)) (W : Finset γ) (g : γ → δ) (ws : W.card=N)
    (dataEq : ∀ k,k≤sampleCutoff j → k≤N →
      ((collisionFree (Ico a (a+N)) (fun i : ℕ ↦ i.factorial%p) k).card:ℝ)/(N.choose k)=
        ((collisionFree W g k).card:ℝ)/(N.choose k)) :
    let V := Ico a (a+N)
    let f := fun i : ℕ ↦ i.factorial%p
    histogram V f (V.image f)=histogram W g (W.image g) := by
  let V := Ico a (a+N)
  let f (i : ℕ) := i.factorial%p
  have vs : V.card=N := by simp [V]
  apply bounded_energy_recovery V f W g vs ws size (local_pair_mass prime start inside pos)
  exact probability_counts V f W g vs ws dataEq

theorem canonical_histogram {p j : ℕ} (prime : p.Prime) (size : p-1≤2^(10*j))
    (W : Finset γ) (g : γ → δ) (ws : W.card=p-1)
    (dataEq : ∀ k,k≤sampleCutoff j →
      (collisionFree (Ico 1 p) (fun i : ℕ ↦ i.factorial%p) k).card=(collisionFree W g k).card) :
    let V := Ico 1 p
    let f := fun i : ℕ ↦ i.factorial%p
    histogram V f (V.image f)=histogram W g (W.image g) := by
  apply bounded_energy_recovery (Ico 1 p) _ W g (by simp) ws size (factorial_pair_bounds prime).2 dataEq

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.late_count_zero
#print axioms Erdos478.ProfileRecovery.probability_counts
#print axioms Erdos478.ProfileRecovery.interval_histogram
#print axioms Erdos478.ProfileRecovery.canonical_histogram
