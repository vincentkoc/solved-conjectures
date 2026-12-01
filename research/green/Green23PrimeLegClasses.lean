import Green23FixedLegResidue

/-! The two roots of two give two square classes, which coincide precisely when minus one is square. -/

namespace Green23PrimeLegClasses

open Green23FixedLegResidue Green23ResidueCharts

theorem scaled_unit_square {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r c : F} (hr : r ≠ 0) (hc : c ≠ 0) :
    (∃ u : Fˣ, r = c*(u:F)^2) ↔ quadraticChar F r = quadraticChar F c := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [map_mul, quadraticChar_sq_one' u.ne_zero, mul_one]
  · intro h
    have hd := div_ne_zero hr hc
    have h1 : quadraticChar F (r/c) = 1 := by
      have hh : quadraticChar F (r/c) * quadraticChar F c = quadraticChar F c := by
        rw [← map_mul, div_mul_cancel₀ r hc, h]
      rcases quadraticChar_dichotomy hc with e|e <;> rw [e] at hh <;> omega
    obtain ⟨s,hs⟩ := (quadraticChar_one_iff_isSquare hd).mp h1
    have ns : s ≠ 0 := by rintro rfl; simp_all
    refine ⟨Units.mk0 s ns, ?_⟩
    change r = c*s^2
    rw [pow_two, ← hs, mul_comm c, div_mul_cancel₀ _ hc]

theorem two_character_classes {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a r : F}
    (ha : a^2 = 2) (h2 : (2:F) ≠ 0) (hr : r ≠ 0) :
    RootClass r ↔ quadraticChar F r = quadraticChar F (2*(1+a)) ∨
      quadraticChar F r = quadraticChar F (-1) * quadraticChar F (2*(1+a)) := by
  let c := 2*(1+a)
  let e := 2*(1-a)
  have prod : e*c=(-1:F)*2^2 := by dsimp [e,c]; linear_combination -4*ha
  have nz : e*c ≠ 0 := prod ▸ mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ h2)
  have ec := (mul_ne_zero_iff.mp nz)
  have hmul : quadraticChar F e * quadraticChar F c = quadraticChar F (-1) := by
    rw [← map_mul,prod,map_mul,quadraticChar_sq_one' h2,mul_one]
  have he : quadraticChar F e = quadraticChar F (-1)*quadraticChar F c := by
    rcases quadraticChar_dichotomy ec.2 with h|h <;> rw [h] at hmul ⊢ <;> linarith
  change RootClass r ↔ quadraticChar F r = quadraticChar F c ∨ _
  rw [← he, ← scaled_unit_square hr ec.2, ← scaled_unit_square hr ec.1]
  constructor
  · rintro ⟨b,hb,u,hu⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hb.trans ha.symm) with h|h
    · exact Or.inl ⟨u,by simpa only [h,c] using hu⟩
    · exact Or.inr ⟨u, by simpa only [h, sub_eq_add_neg, e] using hu⟩
  · rintro (⟨u, hu⟩|⟨u, hu⟩)
    · exact ⟨a,ha,u,hu⟩
    · exact ⟨-a,by simpa only [neg_sq] using ha,u,by simpa only [e, sub_eq_add_neg] using hu⟩

theorem prime_seven {p : ℕ} [Fact p.Prime] (h7 : p % 8 = 7) {r : ZMod p} (hr : r ≠ 0) :
    ∀ B, Occurs (fun x y ↦ x = r ∧ y = r) B := by
  have hp : p.Prime := Fact.out
  have h2 : p ≠ 2 := by omega
  have two : (2:ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 2 p).mp
    intro e
    have pd : p ∣ 2 := this (by exact_mod_cast e)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp pd)
  obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr (Or.inr h7)
  have ha' : a^2 = 2 := by simpa only [pow_two] using ha.symm
  apply (fixed_unit_arbitrarily_large hp.pos (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    (isUnit_iff_ne_zero.mpr hr)).mp
  apply (two_character_classes ha' two hr).mpr
  have hn : quadraticChar (ZMod p) (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun h ↦ (ZMod.exists_sq_eq_neg_one_iff.mp h) (by omega))
  have nc : 2*(1+a) ≠ 0 := by
    apply mul_ne_zero two
    intro e
    have ea : a = -1 := by linear_combination e
    rw [ea] at ha'
    norm_num at ha'
    exact one_ne_zero (by linear_combination -ha')
  rw [hn]
  rcases quadraticChar_dichotomy hr with u|u <;>
    rcases quadraticChar_dichotomy nc with v|v <;> simp [u,v]

theorem prime_one {p : ℕ} [Fact p.Prime] (h1 : p % 8 = 1) {a r : ZMod p} (ha : a^2 = 2)
    (hr : r ≠ 0) : Occurs (fun x y ↦ x = r ∧ y = r) 0 ↔
      quadraticChar (ZMod p) r = quadraticChar (ZMod p) (2*(1+a)) := by
  have hp : p.Prime := Fact.out
  have two : (2:ZMod p) ≠ 0 := by
    intro e
    have pd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast e)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp pd
    omega
  rw [fixed_unit_class hp.pos (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
    (isUnit_iff_ne_zero.mpr hr),two_character_classes ha two hr]
  have hn : quadraticChar (ZMod p) (-1) = 1 := (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  simp only [hn,one_mul,or_self]

end Green23PrimeLegClasses
