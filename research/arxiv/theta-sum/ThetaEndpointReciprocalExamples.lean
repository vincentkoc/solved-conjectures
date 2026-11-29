import ThetaEndpointLargeWave

/-! Super-square-root incomplete reciprocal sums with a short numerator and a prime of controlled size. -/
namespace Arxiv.«2501.03234».ThetaEndpointReciprocalExamples
open Filter Real Finset ThetaSquarefreeEndpoint ThetaEndpointPrimeWindow ThetaEndpointLargeWave
open ThetaAdditiveReciprocity ThetaReciprocalPrefixes
noncomputable section

theorem transfer {p N j : ℕ} [Fact p.Prime] (ho : _root_.Odd p) (hN : 0 < N) (h : N^2 < p) (hj : j ≤ N) :
    ‖recipSum N ((j:ZMod p)/4)-horizontal p N (j:ℤ)‖≤2 := by
  have hN' : N < p := (Nat.le_self_pow (by decide : 2≠0) N).trans_lt h
  have hpos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN₀ : (0:ℝ) < N := by exact_mod_cast hN
  have hH : (harmonic N:ℝ) ≤ N := (harmonic_le_one_add_log _).trans (by linarith only [log_le_sub_one_of_pos hN₀])
  have HH := approximation (p:=p) ho hN' (j:ℤ)
  simp only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j)] at HH
  apply HH.trans
  have hnum : Real.pi*(j:ℝ)≤4*N := mul_le_mul Real.pi_lt_four.le (by exact_mod_cast hj)
    (Nat.cast_nonneg _) (by norm_num)
  calc
    _ ≤ (4*(N:ℝ)/(2*p))*N := mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) hH
      (by simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast];positivity) (by positivity)
    _ ≤ 2 := by
      rw [div_mul_eq_mul_div,(div_le_iff₀ (by positivity : (0:ℝ)<2*p))]
      have hsq : (N:ℝ)^2 < p := by exact_mod_cast h
      nlinarith

theorem primes (hL : TenthPowerOne) (A : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ a : ℕ in atTop,∃ p : ℕ,∃ hp : p.Prime,p%8=1 ∧
      (length a)^2 < p ∧ 32*(log (length a:ℝ))^2 ≤ log p ∧ log p≤131072*(log (length a:ℝ))^2 ∧
      letI : Fact p.Prime := ⟨hp⟩
      ∃ j∈Ico 1 (radius a), C*radius a*(log (length a:ℝ))^A<‖recipSum (length a) ((j:ZMod p)/4)‖ := by
  filter_upwards [horizontal_wave hL A (C:=C+2) (by linarith),sizes] with a h hs
  obtain ⟨p,hp,h8,hsq,hl,hu,j,hj,H⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let D := radius a
  have hD : 0 < D := by unfold D radius side steps;positivity
  have hN : 0 < length a := pow_pos hD 2
  have hodd : _root_.Odd p := hp.odd_of_ne_two (by intro he;subst p;norm_num at h8)
  have hjN := (mem_Ico.mp hj).2.le.trans (Nat.le_self_pow (by decide : 2≠0) D)
  have hz := transfer (p:=p) hodd hN hsq hjN
  have H' := norm_sub_norm_le (horizontal p (length a) (j:ℤ)) (recipSum (length a) ((j:ZMod p)/4))
  rw [norm_sub_rev] at H'
  have hd₁ : (1:ℝ) ≤ radius a := by exact_mod_cast hD
  have hlog := one_le_pow₀ hs.1 (n:=A)
  refine ⟨p,hp,h8,hsq,hl,hu,j,hj,?_⟩
  nlinarith only [H,H',hz,mul_le_mul hd₁ hlog (by norm_num) (by positivity)]

#print axioms transfer
#print axioms primes
end
end Arxiv.«2501.03234».ThetaEndpointReciprocalExamples
