import ThetaConductorHarmonicTail

/-! Transfer from a short character polynomial to fourth powers at one. -/
namespace Arxiv.«2501.03234».ThetaLValueFourthTruncation
open Finset Real Complex DirichletCharacter ThetaConductorHarmonicTail
open ThetaPrimitiveMomentLower
noncomputable section
variable {q : ℕ} [NeZero q]
local notation "Char" => DirichletCharacter ℂ q

def logs (q : ℕ) : ℝ := 1+Real.log q

theorem one_le_logs : 1≤logs q := by
  have := Real.log_nonneg (show (1:ℝ)≤q by exact_mod_cast NeZero.pos q)
  unfold logs;linarith

omit [NeZero q] in
theorem short_bound (χ : Char) {N : ℕ} (hN : N≤q) : ‖shortSum N χ‖≤logs q := by
  unfold shortSum
  calc _ ≤ ∑ n∈range N,ThetaHarmonicCollisions.coeff n := (norm_sum_le ..).trans (sum_le_sum (fun n _ => by
          rw [norm_div,Complex.norm_natCast];change _≤(n:ℝ)⁻¹
          simpa only [one_div] using div_le_div_of_nonneg_right (χ.norm_le_one _) (Nat.cast_nonneg n)))
       _ ≤ (harmonic q:ℝ) := ThetaHarmonicCollisions.total (range N) (range_mono hN)
       _ ≤ _ := harmonic_le_one_add_log q

theorem square_error {N : ℕ} (hN : 0 < N) (hNq : N≤q) :
    ∑ χ∈good q,‖LFunction χ 1-shortSum N χ‖^2≤
      2+4*q*logs q/N+16*(logs q)^2 := by
  let L := logs q
  have L₁ := one_le_logs (q:=q)
  have hq := NeZero.pos q
  have qpos := Nat.cast_pos (α:=ℝ).mpr hq
  have npos := Nat.cast_pos (α:=ℝ).mpr hN
  have hK : N≤q^2 := by nlinarith only [hNq,hq]
  have H := mean_square (good q) (fun χ hχ => ThetaOddCharacterMean.ne_one ((mem_good _).mp hχ).1) hN hK
  have hc : ((good q).card:ℝ)≤q := by
    have h := card_le_univ (good q)
    rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity ℂ] at h
    exact_mod_cast h.trans (Nat.totient_le q)
  have hK' : (harmonic (q^2):ℝ)≤2*L := by
    apply (harmonic_le_one_add_log _).trans
    push_cast;rw [Real.log_pow];dsimp [L,logs];linarith
  have hnn : (0:ℝ)≤harmonic (q^2) := by exact_mod_cast (harmonic_pos (pow_pos hq 2).ne').le
  have ht : (q.totient:ℝ)≤q := by exact_mod_cast Nat.totient_le q
  push_cast at H
  have ht₁ : 2*((good q).card:ℝ)*((q:ℝ)/q^2)^2≤2 := by
    rw [show ((q:ℝ)/q^2)^2=1/q^2 by field_simp]
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    nlinarith only [hc,hq1,sq_nonneg ((q:ℝ)-1)]
  apply H.trans
  have hb : ((harmonic (q^2):ℝ)/N+2*(harmonic (q^2):ℝ)^2/q)≤2*L/N+2*(2*L)^2/q := by gcongr
  have h₂ := mul_le_mul (show 2*(q.totient:ℝ)≤2*q by linarith only [ht]) hb (by positivity) (by positivity)
  have he : 2*(q:ℝ)*(2*L/N+2*(2*L)^2/q)=4*q*L/N+16*L^2 := by field_simp;ring
  rw [he] at h₂
  dsimp only [L] at h₂
  linarith only [ht₁,h₂]

theorem transfer {N : ℕ} (hN : 0 < N) (hNq : N≤q) :
    ∑ χ∈good q,‖LFunction χ 1‖^4≤8*(∑ χ∈good q,‖shortSum N χ‖^4)+
      72*(logs q)^2*(2+4*q*logs q/N+16*(logs q)^2) := by
  let L := logs q
  let E := fun χ : Char => LFunction χ 1-shortSum N χ
  have L₁ := one_le_logs (q:=q)
  have row (χ : Char) (hχ : χ∈good q) :
      ‖LFunction χ 1‖^4≤8*‖shortSum N χ‖^4+72*L^2*‖E χ‖^2 := by
    have hp := short_bound χ hNq
    have hl := ThetaConductorDecay.lvalue_bound χ (ThetaOddCharacterMean.ne_one ((mem_good _).mp hχ).1)
    have he : ‖E χ‖≤3*L := (norm_sub_le ..).trans (by dsimp [L,logs] at *;linarith only [hp,hl,L₁])
    have h4 := pow_le_pow_left₀ (norm_nonneg _) he 2
    have h₀ := norm_add_le (E χ) (shortSum N χ)
    have ee : E χ+shortSum N χ=LFunction χ 1 := sub_add_cancel ..
    rw [ee] at h₀
    have hsum := (pow_le_pow_left₀ (norm_nonneg _) h₀ 4).trans (add_pow_le (norm_nonneg _) (norm_nonneg _) 4)
    norm_num at hsum
    nlinarith only [hsum,mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖E χ‖)]
  have H := sum_le_sum row
  simp only [sum_add_distrib,←mul_sum] at H
  exact H.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (square_error hN hNq) (by positivity : 0≤72*(logs q)^2)))

#print axioms square_error
#print axioms transfer
end
end Arxiv.«2501.03234».ThetaLValueFourthTruncation
