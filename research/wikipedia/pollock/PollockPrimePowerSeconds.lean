import PollockPrimePowerLifts

/-! Counting lifted second coordinates at prime powers. -/
namespace PollocksConjecture.LocalPairs

open Finset

noncomputable def seconds (n : ℕ) [NeZero n] (t : ZMod n) : Finset (ZMod n) := by
  classical
  exact univ.filter fun y => ∃ x, scaled x+scaled y=t

theorem prime_power_seconds (p k : ℕ) [Fact p.Prime] (t : ZMod (p^(k+1))) :
    (primeSeconds p (t.val : ZMod p)).card*p^k ≤ (seconds _ t).card := by
  classical
  let A := primeSeconds p (t.val : ZMod p)
  let f (z : ZMod p × ℕ) : ZMod (p^(k+1)) := ↑(z.1.val+p*z.2)
  have cap {z : ZMod p × ℕ} (hz : z ∈ A ×ˢ range (p^k)) :
      z.1.val+p*z.2 < p^(k+1) := by
    have hi := mem_range.mp (mem_product.mp hz).2
    have lv := z.1.val_lt
    rw [pow_succ']
    have := Nat.mul_le_mul_left p (show z.2+1 ≤ p^k by omega)
    nlinarith
  have count : (A ×ˢ range (p^k)).card ≤ (seconds _ t).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨y,j⟩ h
      have good := (mem_product.mp h).1
      obtain ⟨x,root,reg⟩ := (mem_filter.mp good).2
      let Y : ℤ := (y.val+p*j : ℕ)
      have redY : (Y : ZMod p)=y := by simp [Y]
      have redX : ((x.val : ℤ) : ZMod p)=x := by simp
      have hroot : (scaled (x.val : ℤ)+scaled Y-(t.val:ℤ) : ZMod p)=0 := by
        simpa [scaled,Y] using sub_eq_zero.mpr root
      obtain ⟨X,div,_⟩ := lift_integer p t.val Y x.val hroot (redX.symm ▸ reg) k
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^(k+1))).2 (by exact_mod_cast div)
      refine mem_filter.mpr ⟨mem_univ _, (X:ZMod (p^(k+1))),?_⟩
      apply sub_eq_zero.mp
      simpa [f,Y,scaled] using hz
    · rintro ⟨a,i⟩ hi ⟨b,j⟩ hj eq
      have h := congrArg ZMod.val eq
      change ((↑(a.val+p*i) : ZMod (p^(k+1))).val)=((↑(b.val+p*j) : ZMod (p^(k+1))).val) at h
      rw [ZMod.val_natCast_of_lt (cap hi),ZMod.val_natCast_of_lt (cap hj)] at h
      change a.val+p*i=b.val+p*j at h
      have hm := congrArg (·%p) h
      have rv : a.val=b.val := by
        simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.val_lt,Nat.mod_eq_of_lt b.val_lt] using hm
      have eqab : a=b := ZMod.val_injective _ rv
      apply Prod.ext eqab
      simp only [rv,add_right_inj] at h
      exact (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h)
  simpa [A,card_product] using count

theorem prime_power_lower (p k : ℕ) [Fact p.Prime] (t : ZMod (p^(k+1))) :
    p^(k+1) ≤ 5*(seconds _ t).card := by
  have bound := Nat.mul_le_mul_right (p^k) (prime_seconds_lower p (t.val : ZMod p)).2
  have count := prime_power_seconds p k t
  calc
    p^(k+1) = p*p^k := pow_succ' _ _
    _ ≤ _ := by nlinarith

#print axioms PollocksConjecture.LocalPairs.prime_power_seconds
#print axioms PollocksConjecture.LocalPairs.prime_power_lower

end PollocksConjecture.LocalPairs
