import Green53HammingDistanceVariance

/-! # A simultaneous central box for the half-word readings -/

open scoped Pointwise

namespace Green53AlignedGaussianWindows
open Finset Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

theorem energy_box (c : Fin m → J → F) (T : ℕ) (pos : 0<T)
    (large : 2*m*Fintype.card J ≤ T^2) :
    2^Fintype.card J ≤ 2*(Green53AlignedBallPatterns.slab c T).card := by
  classical
  let G := Green53AlignedBallPatterns.slab c T
  let B := (univ : Finset (J → F))\G
  let E (x : J → F) := ∑ i, (rowScore (c i) x)^2
  have nonneg (x) : 0≤E x := sum_nonneg fun i _ => sq_nonneg _
  have cap (x) (hx : x∈B) : (T:ℝ)^2≤E x := by
    have notall : ¬∀ i, |rowScore (c i) x|≤T := by
      intro ok
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,ok⟩)
    push_neg at notall
    obtain ⟨i,hi⟩ := notall
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg T) hi.le 2
    rw [sq_abs] at sq
    exact sq.trans (single_le_sum (s:=univ) (f:=fun j => (rowScore (c j) x)^2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  have total : ∑ x, E x = (m:ℝ)*Fintype.card J*2^Fintype.card J := by
    dsimp only [E]
    rw [sum_comm]
    simp [row_variance,mul_assoc]
  have bound : (B.card:ℝ)*T^2 ≤ (m:ℝ)*Fintype.card J*2^Fintype.card J := by
    calc
      _ = ∑ _x∈B, (T:ℝ)^2 := by simp
      _ ≤ ∑ x∈B, E x := sum_le_sum cap
      _ ≤ ∑ x, E x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => nonneg x)
      _ = _ := total
  have sizes : B.card+G.card=2^Fintype.card J := by
    simpa [B,Fintype.card_fun,show Fintype.card F=2 by decide] using
      (card_sdiff_add_card_eq_card (subset_univ G))
  have exactN : B.card*T^2 ≤ m*Fintype.card J*2^Fintype.card J := by exact_mod_cast bound
  have mid : 2*B.card*T^2 ≤ 2^Fintype.card J*T^2 := by
    calc
      _ = 2*(B.card*T^2) := by ring
      _ ≤ 2*(m*Fintype.card J*2^Fintype.card J) := Nat.mul_le_mul_left _ exactN
      _ = 2^Fintype.card J*(2*m*Fintype.card J) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ large
  have two := Nat.le_of_mul_le_mul_right mid (pow_pos pos 2)
  change 2^Fintype.card J≤2*G.card
  omega
end Green53AlignedGaussianWindows

#print axioms Green53AlignedGaussianWindows.energy_box
