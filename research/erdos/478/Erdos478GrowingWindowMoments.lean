import Erdos478MovingWindowLimit
import Erdos478SaturatedMomentPrimes

/-! # Growing canonical deficits with uniform control of every factorial window -/
namespace Erdos478.PrimeSpacing
open Finset Real Filter Topology WindowAverage SplittingDensity
open scoped Classical
noncomputable section

/-- Along the same primes, the global image misses quadratically many residues
in the stage index, and the binomial pair moment is controlled at every start. -/
theorem growing_deficits_all_windows (m : ℕ) (hm : 0<m) (s b : ℕ → ℝ)
    (hs : ∀ n,0<s n) (hs' : ∀ n,s n<1) (hb : ∀ n,0≤b n) (hb' : ∀ n,b n<1) :
    ∃ P : ℕ → ℕ, StrictMono P ∧ ∀ n, (P n).Prime ∧ m ∣ P n-1 ∧
      ((Ico 1 (P n)).image (fun j => j.factorial%(P n))).card+((n+2).choose 2-1)≤P n-1 ∧
      (∀ k∈Ico 2 (n+2), (endpoints k (P n)).card=k) ∧
      (¬Cluster (P n) (n+1) ⌊(P n:ℝ)^(s n)⌋₊) ∧
      ∀ a H : ℕ, 1≤a → a+H<P n → (((pairEnergy (P n) a H).choose 2:ℕ):ℝ)*(P n:ℝ)^(b n)≤(H:ℝ)^5 := by
  obtain ⟨P,mono,law⟩ := growing_moment_sequence m hm s b hs hs' hb hb'
  refine ⟨P,mono,?_⟩
  intro n
  obtain ⟨pr,⟨sat,sep⟩,good⟩ := law n
  exact ⟨pr,sat.1,sat.2.2,sat.2.1,sep,fun _ _ ha endpt => power_window_moments pr good ha endpt⟩

/-- The two starts 1 and 11 give the same normalized signature when p=23.
The prime occurs at least twice in this individual resultant. -/
theorem repeated_signature_twenty_three : 23^2 ∣ factor 10 4 3 := by
  have sub : ({1,11} : Finset ℕ)⊆signatureStarts 23 10 4 3 := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    obtain rfl|rfl := hi
    · apply mem_filter.mpr
      simp only [mem_range,Collision]
      decide +kernel
    · apply mem_filter.mpr
      simp only [mem_range,Collision]
      decide +kernel
  have sz : 2≤(signatureStarts 23 10 4 3).card := by
    simpa only [card_insert_of_notMem (by decide : 1∉({11}:Finset ℕ)),card_singleton] using card_le_card sub
  exact (pow_dvd_pow 23 sz).trans (signature_power (by decide) (by omega) (by omega) 3)

#print axioms growing_deficits_all_windows
#print axioms repeated_signature_twenty_three
end
end Erdos478.PrimeSpacing
