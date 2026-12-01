import Green23SplitModuli

/-! Positive natural witnesses and the exact effect of scaling on residue colours. -/

namespace Green23PositiveLegPairs

open Green23SplitModuli Green23PrimitiveCongruentLegs

def Witness (m d x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ x ≡ y [MOD m] ∧ x.gcd y = d ∧ IsSquare (x^2+y^2)

theorem primitive_large {q : ℕ} (hq : 0 < q) (h : Admissible q) (B : ℕ) :
    ∃ x y, B < x ∧ B < y ∧ Witness q 1 x y := by
  obtain ⟨t, ht, he, hr⟩ := large_even_parameter hq h B
  have hts : 1 ≤ t^2 := by nlinarith
  let x := t^2-1
  let y := 2*t
  let z := t^2+1
  have hx : x+1 = t^2 := Nat.sub_add_cancel hts
  have hc : x ≡ y [MOD q] := by
    have e : x+1 ≡ y+1 [MOD q] := by simpa only [hx, y] using hr
    exact Nat.ModEq.add_right_cancel' 1 e
  have hp := even_parameter (t := (t : ℤ)) (by exact_mod_cast Nat.even_iff.mp he)
  have hg : x.gcd y = 1 := by
    have ex : (x : ℤ) = (t : ℤ)^2 - 1 := by simp [x, Int.natCast_sub hts]
    have ey : (y : ℤ) = 2*(t : ℤ) := by simp [y]
    rw [← Int.gcd_natCast_natCast, ex, ey]
    exact hp.2
  have hsq : x^2+y^2=z*z := by dsimp [x,y,z] at *; nlinarith only [hx, congrArg (fun v ↦ v^2) hx]
  have hxb : B < x := by nlinarith only [ht, hx, Nat.zero_le t]
  have hyb : B < y := by dsimp [y]; omega
  exact ⟨x,y,hxb,hyb,by omega,by omega,hc,hg,z,hsq⟩

theorem scale_modEq {m d a b : ℕ} (h : a ≡ b [MOD m / m.gcd d]) :
    d*a ≡ d*b [MOD m] := by
  apply (h.mul_left' d).of_dvd
  calc
    m = m.gcd d * (m/m.gcd d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)).symm
    _ ∣ d * (m/m.gcd d) := mul_dvd_mul_right (Nat.gcd_dvd_right m d) _

theorem scale_witness {m d x y : ℕ} (hd : 0 < d) (h : Witness (m / m.gcd d) 1 x y) :
    Witness m d (d*x) (d*y) := by
  obtain ⟨hx,hy,hr,hg,z,hz⟩ := h
  refine ⟨Nat.mul_pos hd hx, Nat.mul_pos hd hy, scale_modEq hr, ?_, d*z, ?_⟩
  · rw [Nat.gcd_mul_left, hg, mul_one]
  · calc
      _ = d^2*(x^2+y^2) := by ring
      _ = _ := by rw [hz]; ring

theorem admissible_of_witness {m d x y : ℕ} (hm : 0 < m) (h : Witness m d x y) :
    Admissible (m / m.gcd d) := by
  obtain ⟨hx, hy, hc, hg, z, hz⟩ := h
  have ht : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    exact_mod_cast (show x*x+y*y=z*z by simpa only [pow_two] using hz)
  have dpos : 0 < d := hg ▸ Nat.gcd_pos_of_pos_left y hx
  have dx : d ∣ x := hg ▸ Nat.gcd_dvd_left x y
  have dy : d ∣ y := hg ▸ Nat.gcd_dvd_right x y
  have e : x/d ≡ y/d [MOD m/m.gcd d] := by
    apply Nat.ModEq.cancel_left_div_gcd hm
    simpa only [Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dy] using hc
  intro p hp hdiv
  have e' := e.of_dvd hdiv
  have ht' := ht.normalize
  rw [Int.gcd_natCast_natCast, hg] at ht'
  apply prime_of_congruent_legs hp ht'
  · rw [← Int.natCast_div, ← Int.natCast_div, Int.gcd_natCast_natCast]
    simpa only [hg] using (Nat.coprime_div_gcd_div_gcd (m := x) (n := y) (hg.symm ▸ dpos)).gcd_eq_one
  · rw [← Int.natCast_div, ← Int.natCast_div]
    exact Int.natCast_modEq_iff.mpr e'

end Green23PositiveLegPairs
