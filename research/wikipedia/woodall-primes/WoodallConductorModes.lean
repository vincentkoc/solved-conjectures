import WoodallCompleteBlocks

/-! # Reduction of all nonconstant characters to primitive complete blocks -/

open Finset AddChar ZMod
namespace WoodallPrimes.ResidueDistribution

theorem character_cancel_factor {m d h : ℕ} [NeZero m] [NeZero d]
    (hm : m = h*d) (hh : 0 < h) (x : ℕ) :
    stdAddChar ((h*x:ℕ):ZMod m) = stdAddChar (x:ZMod d) := by
  simp only [stdAddChar_apply,toCircle_natCast]
  congr 1
  rw [hm]
  push_cast
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp

theorem block_period {m a b g : ℕ} [NeZero m] (hg : g.Coprime m) (u k : ℕ) :
    (value a b g (u+(m.totient*m)*k):ZMod m) = (value a b g u:ZMod m) := by
  have hp : (g:ZMod m)^m.totient=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient hg)
  rw [Nat.mul_assoc,on_slice hp]
  push_cast
  simp

theorem multiple_blocks {m a b g T : ℕ} [NeZero m] (hm : 1 < m)
    (ha : a.Coprime m) (hg : g.Coprime m) (hT : m.totient*m ∣ T) :
    ∑ n ∈ range T, stdAddChar (value a b g n:ZMod m) = 0 := by
  obtain ⟨l,rfl⟩ := hT
  rw [rectangular_sum]
  simp_rw [block_period hg]
  simp [primitive_block hm ha hg]

theorem all_modes {m a b g : ℕ} [NeZero m] (ha : a.Coprime m) (hg : g.Coprime m)
    (k : ZMod m) (hk : k ≠ 0) :
    ∑ n ∈ range (m.totient*m), stdAddChar (k*(value a b g n:ZMod m)) = 0 := by
  have hm0 := NeZero.pos m
  have hk0 : 0 < k.val := by
    by_contra! h
    apply hk
    have he : k.val=0 := by omega
    simpa [he] using (ZMod.natCast_zmod_val k).symm
  let h := k.val.gcd m
  let d := m/h
  let l := k.val/h
  have hh : 0 < h := Nat.gcd_pos_of_pos_right _ hm0
  have hm : h*d=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have he : h*l=k.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hd : 1 < d := by
    have hkm := k.val_lt
    have hhk := Nat.le_of_dvd hk0 (Nat.gcd_dvd_left k.val m)
    change h ≤ k.val at hhk
    by_contra! hh'
    have hmh : m ≤ h := by simpa only [hm,Nat.mul_one] using Nat.mul_le_mul_left h hh'
    exact (not_le_of_gt hkm) (hmh.trans hhk)
  have : NeZero d := ⟨by omega⟩
  have hdvd : d ∣ m := ⟨h,by rw [← hm,Nat.mul_comm]⟩
  have hl : l.Coprime d := Nat.coprime_div_gcd_div_gcd hh
  have hval (n : ℕ) : k*(value a b g n:ZMod m) =
      ((h*value (l*a) (l*b) g n:ℕ):ZMod m) := by
    rw [← ZMod.natCast_zmod_val k,← Nat.cast_mul]
    congr 1
    rw [← he]
    unfold value
    ring
  simp_rw [hval,character_cancel_factor hm.symm hh]
  exact multiple_blocks hd (hl.mul_left (ha.of_dvd_right hdvd)) (hg.of_dvd_right hdvd)
    (Nat.mul_dvd_mul (Nat.totient_dvd_of_dvd hdvd) hdvd)

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.character_cancel_factor
#print axioms WoodallPrimes.ResidueDistribution.block_period
#print axioms WoodallPrimes.ResidueDistribution.multiple_blocks
#print axioms WoodallPrimes.ResidueDistribution.all_modes
