import HosoyaBilateralFrobeniusCofactor

/-! Frobenius at any integer offset in the bilateral upper sequence. -/
namespace Arxiv.«2211.10788».SignedPrimeTails
open CongruenceClosure ShiftedPrimeTails

private theorem translate {q : ℕ} [NeZero q] (u v w z : ℤ) :
    ∃ r : ℕ, (signed (r+u) : ZMod q)=signed (z+u) ∧
      (signed (r+v) : ZMod q)=signed (z+v) ∧ (signed (r+w) : ZMod q)=signed (z+w) := by
  obtain ⟨a,ha,pa⟩ := signed_forward_period q (z+u)
  obtain ⟨b,hb,pb⟩ := signed_forward_period q (z+v)
  obtain ⟨c,hc,pc⟩ := signed_forward_period q (z+w)
  let D := a*b*c*(z.natAbs+1)
  have gain : z.natAbs+1 ≤ D := Nat.le_mul_of_pos_left _ (by positivity)
  let r := (z+(D:ℤ)).toNat
  have eq : (r:ℤ)=z+D := by dsimp [r]; omega
  have lift (s : ℤ) (T : ℕ) (dv : T∣D)
      (period : ∀ n : ℤ, z+s≤n → n ≡ z+s [ZMOD T] → (signed n : ZMod q)=signed (z+s)) :
      (signed ((r:ℤ)+s) : ZMod q)=signed (z+s) := by
    apply period _ (by omega)
    rw [eq,Int.modEq_iff_dvd,show z+s-(z+(D:ℤ)+s)= -(D:ℤ) by ring,Int.dvd_neg]
    exact_mod_cast dv
  exact ⟨r,lift u a (by dsimp [D];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) pa,
    lift v b (by dsimp [D];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) pb,
    lift w c (by dsimp [D];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _) pc⟩

theorem signed_frobenius {q : ℕ} (qp : q.Prime) (away : q≠5) (z : ℤ) (m : ℕ) :
    (signed (z+(q*m:ℕ)) : ZMod q)=signed (z+m) ∨
    (signed (z+(q*m:ℕ)) : ZMod q)=(-1:ZMod q)^m*signed (z-m) := by
  let _ : NeZero q := ⟨qp.ne_zero⟩
  obtain ⟨r,hr,plus,minus⟩ := translate (q:=q) ((q*m:ℕ):ℤ) (m:ℤ) (-(m:ℤ)) z
  simp only [←sub_eq_add_neg] at minus
  rw [←hr,←plus,←minus]
  simp only [←Nat.cast_add,signed_nat,Int.cast_natCast]
  rcases shifted_frobenius qp away r m with h|h
  · exact Or.inl h
  · exact Or.inr (by simpa only [conjugate_eq_signed,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using h)

#print axioms signed_frobenius
end Arxiv.«2211.10788».SignedPrimeTails
