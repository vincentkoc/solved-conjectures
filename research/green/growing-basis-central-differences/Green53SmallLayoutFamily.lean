import Green53ShortCapVolumes

/-! # Volume bounds on the exceptional-row patterns and all sampled subsets -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingShiftPairs

theorem exceptional_masks (n u : ℕ) (len : 128*u≤n) :
    (small_subsets (Fin n) u).card ≤ 2^(n/4+2) := by
  have h := small_subset_volume (J:=Fin n) 0 n u 4 (by simp) (by decide) (by omega)
  have pos : 0<(2:ℕ)^(n/4+1) := by positivity
  rw [show n/4+2=n/4+1+1 by omega,pow_succ]
  omega

theorem sampled_masks (K n t : ℕ) (short : 1024*((K+1)*t)≤n) :
    (short_supports K n t).card+1 ≤ 2^(n/8+3) := by
  let m := n/2+1
  let s := 32*(K+1)
  have room : K*n ≤ (2*K+1+1)*m := by
    have h := Nat.mul_le_mul_left K (show n≤2*m by dsimp [m]; omega)
    nlinarith
  have L : 16*(2*K+1+1)≤2^s := by have := Nat.lt_two_pow_self (n:=s); dsimp [s] at *; omega
  have h := small_subset_volume (J:=Fin K × Fin n) (2*K+1) m t s (by simpa using room) L
    (by dsimp [s,m]; nlinarith [Nat.div_add_mod n 2,Nat.mod_lt n (by decide : 0<2)])
  have sub : short_supports K n t ⊆ small_subsets (Fin K × Fin n) t :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
  have base := (card_le_card sub).trans h
  have ex : m/4+1 ≤ n/8+2 := by dsimp [m]; omega
  have cap : (2:ℕ)^(m/4+1) ≤ 2^(n/8+2) := Nat.pow_le_pow_right (by decide) ex
  have pos : 2^1≤(2:ℕ)^(n/8+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show n/8+3=n/8+2+1 by omega,pow_succ]
  omega

theorem bin_choices (K M n : ℕ) (pos : 0<M) (room : 128*((K+1)*M)≤n) :
    (K+1)*M^K ≤ 2^(n/64) ∧ K^2 ≤ 2^(n/32) := by
  have K₁ := (Nat.lt_two_pow_self (n:=K+1)).le
  have MK := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=M)).le K
  have high := Nat.mul_le_mul K₁ MK
  rw [←pow_mul,←pow_add] at high
  have m : K+1≤(K+1)*M := by simpa using Nat.mul_le_mul_left (K+1) pos
  have w : M*K≤(K+1)*M := by nlinarith
  have a : K+1+M*K≤n/64 := by omega
  have b := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=K)).le 2
  rw [←pow_mul] at b
  exact ⟨high.trans (Nat.pow_le_pow_right (by decide) a), b.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.exceptional_masks
#print axioms Green53GrowingShiftPairs.sampled_masks
#print axioms Green53GrowingShiftPairs.bin_choices
