import Green22BlockSeparation

/-! # A sum-product avoiding colouring on a long multiplicative block -/

open Green22ValuationBands Green22QuantitativeCharacters Green22PhaseColours Green22BlockSeparation

namespace Green22AvoidingBlock

noncomputable def time (M a : ℕ) : ℝ := Classical.choose (valuation_time M (4*Real.pi/(3*a)))

theorem time_spec (M a : ℕ) : time M a ∈ Set.Icc 0 (height M) ∧
    ∀ y, 0 < y → y ≤ M → ‖wave (time M a*Real.log y)-wave ((4*Real.pi/(3*a))*v y)‖ < 1/32 :=
  Classical.choose_spec (valuation_time M _)

noncomputable def position (M n : ℕ) : ℂ :=
  wave (time M (2^(band M (v n)-2))*Real.log n)

noncomputable def label (M n : ℕ) : ℕ :=
  25 * band M (v n) + 5 * (colour (position M n)).1 + (colour (position M n)).2

def palette (M : ℕ) : ℕ := 25*(3+Nat.log 2 (2*Nat.log 2 M))

theorem label_lt (M n : ℕ) : label M n < palette M := by
  obtain ⟨hr,hi⟩ := colour_bound (z:=position M n) (norm_wave _)
  have hb := band_bound M (v n)
  unfold label palette
  omega

theorem label_inj_parts {M m n : ℕ} (h : label M m = label M n) :
    band M (v m) = band M (v n) ∧ colour (position M m) = colour (position M n) := by
  obtain ⟨hr,hi⟩ := colour_bound (z:=position M m) (norm_wave _)
  obtain ⟨hs,hj⟩ := colour_bound (z:=position M n) (norm_wave _)
  unfold label at h
  exact ⟨by omega, Prod.ext (by omega) (by omega)⟩

theorem avoid_block {x y X B : ℕ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x)
    (hs : X ≤ x+y) (hp : x*y < B*X) (hX : 256*(B:ℝ)*height (2*B) ≤ X) :
    label (2*B) (x+y) ≠ label (2*B) (x*y) := by
  intro he
  let M := 2*B
  have hyM : y ≤ M := small_input hx hyx hs hp
  obtain ⟨hband,hpos⟩ := label_inj_parts he
  obtain ⟨_,hd,_,hindex⟩ := same_band hx hy hyM hband
  let a := 2^(Nat.log 2 (2*v y))
  let t := time M a
  have hsum : position M (x+y) = wave (t*Real.log (x+y:ℕ)) := by
    unfold position
    change band M (v (x+y)) = band M (v (x*y)) at hband
    change band M (v (x*y)) = 2+Nat.log 2 (2*v y) at hindex
    rw [hband,hindex]
    simp [t,a]
  have hprod : position M (x*y) = wave (t*Real.log (x*y:ℕ)) := by
    unfold position
    change band M (v (x*y)) = 2+Nat.log 2 (2*v y) at hindex
    rw [hindex]
    simp [t,a]
  have hc := colour_close (z:=position M (x*y)) (w:=position M (x+y))
    (norm_wave _) (norm_wave _) hpos.symm
  rw [hsum,hprod,norm_wave_difference] at hc
  have hsep := band_angle (a:=a) (by dsimp [a]; positivity) (Nat.pow_log_le_self 2 (by omega : 2*v y ≠ 0))
    (by simpa [a,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*v y))
  obtain ⟨ht,hgood⟩ := time_spec M a
  have herr := displacement hx hy hyx hs hp hX ht
  have hnear := hgood y hy hyM
  let target := wave ((4*Real.pi/(3*a))*v y)
  let small := wave (t*Real.log y)
  let displacementPhase := wave (t*Real.log (x*y:ℕ)-t*Real.log (x+y:ℕ))
  have h1 : dist target small < 1/32 := by rwa [dist_comm,dist_eq_norm]
  have h2 : dist small displacementPhase ≤ 1/16 := by rwa [dist_comm,dist_eq_norm]
  have h3 : dist displacementPhase 1 ≤ 1 := by rwa [dist_eq_norm]
  have h4 : (4/3:ℝ) ≤ dist target 1 := by rwa [dist_eq_norm]
  linarith [dist_triangle target small displacementPhase, dist_triangle target displacementPhase 1]

#print axioms avoid_block
end Green22AvoidingBlock
