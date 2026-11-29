import Green53HeavyRowVariance

/-! # A central event containing at least half the inputs -/

open scoped Pointwise

namespace Green53HeavyBasisWindows
open Finset Green53SparseFrameReadings
open scoped Classical
variable {I P J : Type*} [Fintype I] [Fintype P] [Fintype J]

noncomputable def heavySlab (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (H : Finset J) (T : ℕ) := univ.filter fun x => ∀ z, |heavyScore b c p H z x| ≤ T

theorem heavy_half (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (p : P → J → F) (H : Finset J) (T : ℕ) (tp : 0<T) (enough : 2*Fintype.card (I×P)*H.card ≤ T^2) :
    2^Fintype.card J ≤ 2*(heavySlab b c p H T).card := by
  classical
  let G := heavySlab b c p H T
  let V := (univ : Finset (J → F)) \ G
  let E (x : J → F) := ∑ z,(heavyScore b c p H z x)^2
  let m := Fintype.card (I×P)
  have nonneg (x) : 0≤E x := sum_nonneg fun _ _ => sq_nonneg _
  have cap (x) (hx : x∈V) : (T:ℝ)^2 ≤ E x := by
    have notall : ¬∀ z, |heavyScore b c p H z x|≤T := fun all =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,all⟩)
    push_neg at notall
    obtain ⟨z,hz⟩ := notall
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg T) hz.le 2
    rw [sq_abs] at sq
    exact sq.trans (single_le_sum (s:=univ) (f:=fun z => (heavyScore b c p H z x)^2)
      (fun _ _ => sq_nonneg _) (mem_univ z))
  have total : ∑ x,E x ≤ (m:ℝ)*H.card*2^Fintype.card J := by
    dsimp only [E]
    rw [sum_comm]
    calc
      _ ≤ ∑ _z:I×P,(H.card:ℝ)*2^Fintype.card J := sum_le_sum fun z _ => heavy_variance b c p H z
      _ = _ := by simp [m,mul_assoc]
  have bound : (V.card:ℝ)*T^2 ≤ (m:ℝ)*H.card*2^Fintype.card J := by
    calc
      _ = ∑ _x∈V,(T:ℝ)^2 := by simp
      _ ≤ ∑ x∈V,E x := sum_le_sum cap
      _ ≤ ∑ x,E x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => nonneg x)
      _ ≤ _ := total
  have sizes : V.card+G.card=2^Fintype.card J := by
    simpa [V,Fintype.card_fun,show Fintype.card F=2 by decide] using card_sdiff_add_card_eq_card (subset_univ G)
  have nb : V.card*T^2 ≤ m*H.card*2^Fintype.card J := by exact_mod_cast bound
  have mid : 2*V.card*T^2 ≤ 2^Fintype.card J*T^2 := by
    calc
      _ = 2*(V.card*T^2) := by ring
      _ ≤ 2*(m*H.card*2^Fintype.card J) := Nat.mul_le_mul_left _ nb
      _ = 2^Fintype.card J*(2*m*H.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ enough
  have two := Nat.le_of_mul_le_mul_right mid (pow_pos tp 2)
  change 2^Fintype.card J≤2*G.card
  omega
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.heavySlab
#print axioms Green53HeavyBasisWindows.heavy_half
