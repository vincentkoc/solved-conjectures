import Green51OddBallWindow
import Green51RadialIntermediateRanks

/-! # The optimal codimension at every critical density coefficient for symmetric cube sets -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Filter Real Green53ParityThreshold Green51SymmetricLayers Green51HammingCapacity
open scoped Pointwise Classical Topology

def Law (c : ℝ) (b : ℕ) : Prop := ∀ᶠ n : ℕ in atTop, ∀ α : ℝ,
  α > 1/2 - c/sqrt (n:ℝ) → α ≤ 1 → n ≤ guaranteedRank n α+b

theorem rank_le_input {n : ℕ} {α : ℝ} {A : Finset (𝔽₂ n)}
    (inv : PermutationInvariant A) (dense : α ≤ (A.dens:ℝ)) :
    guaranteedRank n α ≤ maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) :=
  Nat.sInf_le ⟨A,inv,dense,rfl⟩

theorem unrestricted_le (n : ℕ) {α : ℝ} (upper : α ≤ 1) :
    Green51.guaranteedMaxCosetDim n α ≤ guaranteedRank n α := by
  let S : Set ℕ := {u | ∃ A : Finset (𝔽₂ n), PermutationInvariant A ∧ α ≤ (A.dens:ℝ) ∧
    maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) = u}
  have full : PermutationInvariant (univ : Finset (𝔽₂ n)) := by intro σ x; simp
  have non : S.Nonempty := ⟨_,univ,full,by simpa using upper,rfl⟩
  obtain ⟨A,_,dense,eq⟩ := Nat.sInf_mem non
  change _ = guaranteedRank n α at eq
  rw [← eq]
  exact Nat.sInf_le (show _ ∈ {maxCosetDim F (𝔽₂ n) ↑(A + A) | (A : Finset (𝔽₂ n)) (_ : A.dens ≥ α)}
    from ⟨A,dense,rfl⟩)

theorem necessary {c : ℝ} (pos : 0 < c) {b : ℕ} (law : Law c b) : c * sqrt (2*π) < b := by
  by_contra! small
  obtain ⟨N,all⟩ := eventually_atTop.mp law
  let n := 2 * N + b + 1
  let α := 1/2 - (b:ℝ) * central n
  have nd : N ≤ n := by dsimp [n]; omega
  have nn : 0 < n := by dsimp [n]; omega
  have rpos : 0 < sqrt (n:ℝ) := by positivity
  have piPos : 0 < sqrt (2*π) := by positivity
  have bound : (b:ℝ)/sqrt (2*π) ≤ c := (div_le_iff₀ piPos).mpr small
  have tight : (b:ℝ) * central n < c/sqrt (n:ℝ) := by
    by_cases bz : b = 0
    · simp only [bz,Nat.cast_zero,zero_mul]; positivity
    · apply (lt_div_iff₀ rpos).mpr
      calc
        _ = b * (sqrt (n:ℝ) * central n) := by ring
        _ < b * (1/sqrt (2*π)) := mul_lt_mul_of_pos_left (central_sqrt n) (by positivity)
        _ = (b:ℝ)/sqrt (2*π) := by ring
        _ ≤ _ := bound
  have non : 0 ≤ (b:ℝ) * central n := by unfold central; positivity
  have lower := all n nd α (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  have mass : α ≤ ((Green50Sharp.ball n N).dens:ℝ) := ball_mass_unshifted (d:=b) (r:=N) rfl
  have high := rank_le_input (ball_invariant n N) mass
  rw [Green51TopLayers.doubled_dimension] at high
  dsimp only [n] at lower high
  omega

theorem sufficient {c : ℝ} (pos : 0 < c) {b : ℕ} (cut : c * sqrt (2*π) < b) : Law c b := by
  have spi : 0 < sqrt (2*π) := by positivity
  have base : 0 < b := by
    by_contra! e
    have b0 : b = 0 := by omega
    rw [b0,Nat.cast_zero] at cut
    exact (mul_pos pos spi).not_gt cut
  by_cases first : b = 1
  · subst b
    have h := (Green51Hyperplane.one_half_codimension_one_iff c pos.le).mpr
      ((lt_div_iff₀ spi).mpr (by simpa using cut))
    filter_upwards [h] with n h α lo up
    exact (h α lo up).trans (Nat.add_le_add_right (unrestricted_le n up) _)
  · by_cases even : b % 2 = 0
    · let u := b/2 - 1
      have eq : b = 2 * (u + 1) := by dsimp [u]; omega
      have ccut : c < (2 * (u:ℝ) + 2)/sqrt (2*π) := by
        rw [lt_div_iff₀ spi]
        rw [eq] at cut
        push_cast at cut
        linarith
      filter_upwards [even_budget_ranks u pos.le ccut] with n rank α density upper
      let S : Set ℕ := {t | ∃ A : Finset (𝔽₂ n), PermutationInvariant A ∧ α ≤ (A.dens:ℝ) ∧
        maxCosetDim F (𝔽₂ n) (↑(A + A) : Set (𝔽₂ n)) = t}
      have full : PermutationInvariant (univ : Finset (𝔽₂ n)) := by intro σ x; simp
      obtain ⟨A,inv,dense,realized⟩ := Nat.sInf_mem
        (show S.Nonempty from ⟨_,univ,full,by simpa using upper,rfl⟩)
      change _ = guaranteedRank n α at realized
      have ans := rank A inv (density.trans_le dense)
      simpa only [realized,← eq] using ans
    · let h := b/2
      have eq : b = 2 * h + 1 := by dsimp [h]; omega
      have hp : 0 < h := by dsimp [h]; omega
      have ccut : c < (2 * (h:ℝ) + 1)/sqrt (2*π) := by
        rw [lt_div_iff₀ spi]
        rw [eq] at cut
        exact_mod_cast cut
      rw [eq]
      exact between_windows h hp pos.le ccut

theorem optimal_radial {c : ℝ} (pos : 0 < c) (b : ℕ) :
    Law c b ↔ ⌊c * sqrt (2*π)⌋₊+1 ≤ b := by
  have nn : 0 ≤ c * sqrt (2*π) := by positivity
  constructor
  · intro law
    have h := necessary pos law
    have f := Nat.floor_le nn
    have cast : (⌊c * sqrt (2*π)⌋₊:ℝ) < (b:ℝ) := f.trans_lt h
    exact Nat.succ_le_of_lt (by exact_mod_cast cast)
  · intro le
    apply sufficient pos
    have f := Nat.lt_floor_add_one (c * sqrt (2*π))
    have cast : ((⌊c * sqrt (2*π)⌋₊:ℕ):ℝ) + 1 ≤ (b:ℝ) := by exact_mod_cast le
    exact f.trans_le cast

end Green51RadialBoundary

#print axioms Green51RadialBoundary.Law
#print axioms Green51RadialBoundary.rank_le_input
#print axioms Green51RadialBoundary.unrestricted_le
#print axioms Green51RadialBoundary.necessary
#print axioms Green51RadialBoundary.sufficient
#print axioms Green51RadialBoundary.optimal_radial
