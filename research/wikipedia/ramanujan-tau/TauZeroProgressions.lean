import FormalConjectures.Wikipedia.RamanujanTau

/-! # Natural density and the vanishing of Ramanujan's coefficients -/

open Finset Filter
open scoped Topology

namespace RamanujanTau.ZeroDensity

noncomputable def zeroCount (X : ℕ) : ℕ :=
  ((Icc 1 X).filter (fun n => τ n = 0)).card

/-- A zero at the index d forces at least M zero coefficients up to d²M by coprime
multiplicativity. This uses the arithmetic progression d(1+dk). -/
theorem progression_bound (hmul : ∀ a b : ℕ, a.Coprime b → τ (a*b) = τ a * τ b)
    {d : ℕ} (hd : 0 < d) (hz : τ d = 0) (M : ℕ) : M ≤ zeroCount (d^2*M) := by
  classical
  let f (k : ℕ) := d*(1+d*k)
  have hinj : Function.Injective f := by
    intro a b he
    change d*(1+d*a) = d*(1+d*b) at he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd he))
  have hsub : (range M).image f ⊆ (Icc 1 (d^2*M)).filter (fun n => τ n = 0) := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    have hco : d.Coprime (1+d*k) := by simp
    have hk' : k+1 ≤ M := mem_range.mp hk
    have hd' : d ≤ d^2 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ d from hd), Nat.zero_le ((d-1)^2)]
    have hl : 1 ≤ f k := Nat.mul_pos hd (by omega)
    have hu : f k ≤ d^2*M := calc
      f k = d + d^2*k := by dsimp [f]; ring
      _ ≤ d^2 * (k+1) := by rw [Nat.mul_add_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hk'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,by rw [show f k = d*(1+d*k) from rfl,hmul _ _ hco,hz,zero_mul]⟩
  simpa [zeroCount,card_image_of_injective _ hinj] using card_le_card hsub

/-- Density zero of the zero coefficients is equivalent to the literal Lehmer conjecture,
assuming the classical Hecke multiplicativity identity for the pinned coefficients. -/
theorem lehmer_iff_density_zero (hmul : ∀ a b : ℕ, a.Coprime b → τ (a*b) = τ a * τ b) :
    (type_of% RamanujanTau.lehmer_ramanujan_tau) ↔
      Tendsto (fun X : ℕ => (zeroCount X : ℝ) / X) atTop (𝓝 0) := by
  constructor
  · intro h
    have h0 (X : ℕ) : zeroCount X = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact h n (mem_Icc.mp (mem_filter.mp hn).1).1 (mem_filter.mp hn).2
    simpa [h0] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro h n hn hz
    have hp : 0 < (n:ℝ)^2 := by positivity
    have he := (tendsto_order.mp h).2 (1/(n:ℝ)^2) (by positivity)
    obtain ⟨B,hB⟩ := eventually_atTop.1 he
    let M := B+1
    have hM : 0 < M := Nat.succ_pos _
    have hX : B ≤ n^2*M := by
      have : 1 ≤ n^2 := Nat.one_le_pow 2 n hn
      calc B ≤ M := Nat.le_succ _
           _ = 1*M := (one_mul _).symm
           _ ≤ _ := Nat.mul_le_mul_right _ this
    have upper := hB _ hX
    have lower : (M : ℝ) ≤ (zeroCount (n^2*M) : ℝ) := by exact_mod_cast progression_bound hmul hn hz M
    push_cast at upper
    rw [div_lt_div_iff₀ (mul_pos hp (by exact_mod_cast hM)) hp] at upper
    nlinarith [mul_le_mul_of_nonneg_right lower hp.le]

#print axioms RamanujanTau.ZeroDensity.progression_bound
#print axioms RamanujanTau.ZeroDensity.lehmer_iff_density_zero
end RamanujanTau.ZeroDensity
