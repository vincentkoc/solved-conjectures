import ThetaFourthMomentReciprocalPrefixes

/-! A common relative discrepancy for all reciprocal prefixes above a chosen length. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaRelativeReciprocalPrefixes
open ThetaReciprocalPrefixes (recipSum odd_sum)
open ThetaReciprocalParity (denom)
variable {p : ℕ} [Fact p.Prime]

lemma initial (hp : p%2=1) {J : ℕ} (jpos : 0<J) {R : ℝ} (rpos : 0≤R)
    (sc : 6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3≤R^4*(J:ℝ)^3)
    {N : ℕ} (lo : J≤N) (hi : N<p) {a : ZMod p} (nz : a≠0) :
    ‖recipSum N a‖≤R*N := by
  have h := ThetaFourthMomentReciprocalPrefixes.original hp hi nz
  have np : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have jl : (J:ℝ)≤N := by exact_mod_cast lo
  have scale := sc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) jl 3) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity : 0≤R*(N:ℝ))
  apply h.trans
  calc 3*(p:ℝ)^2*((N:ℝ)+1)*(1+(harmonic (p/2):ℝ))^3≤(6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3)*N := by
         have h0 : (0:ℝ)≤(harmonic (p/2):ℝ) := by exact_mod_cast (show 0≤harmonic (p/2) by unfold harmonic;positivity)
         have H : 0≤1+(harmonic (p/2):ℝ) := by linarith
         nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg (p:ℝ)) (pow_nonneg H 3)) (sub_nonneg.mpr np)]
       _≤(R^4*(N:ℝ)^3)*N := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)
       _=(R*(N:ℝ))^4 := by ring

theorem interval (hp : p%2=1) {J l n : ℕ} (jpos : 0<J) (start : J≤l) (last : l+n≤p/2)
    {R : ℝ} (rpos : 0≤R)
    (sc : 6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3≤R^4*(J:ℝ)^3)
    {a : ZMod p} (nz : a≠0) :
    ‖∑ j∈range n,ZMod.stdAddChar (a/denom p (l+j))‖≤6*R*(l+n) := by
  have bound (T : ℕ) (lo : J≤T) (hi : T≤p/2) :
      ‖∑ j∈range T,ZMod.stdAddChar (a/denom p j)‖≤3*R*T := by
    rw [odd_sum]
    have A := initial hp jpos rpos sc (N:=2*T) (by omega) (by omega) nz
    have B := initial hp jpos rpos sc (N:=T) lo (by omega) (div_ne_zero nz (ThetaFourier.two_unit hp).ne_zero)
    push_cast at A
    exact (norm_sub_le ..).trans (by linarith only [A,B])
  have he := sum_range_add (fun j => ZMod.stdAddChar (a/denom p j)) l n
  rw [show (∑ j∈range n,ZMod.stdAddChar (a/denom p (l+j)))=
    (∑ j∈range (l+n),ZMod.stdAddChar (a/denom p j))-∑ j∈range l,ZMod.stdAddChar (a/denom p j) by rw [he];abel]
  have A := bound (l+n) (by omega) last
  have B := bound l start (by omega)
  push_cast at A
  exact (norm_sub_le ..).trans (by nlinarith only [A,B,mul_nonneg rpos (Nat.cast_nonneg n : (0:ℝ)≤n)])

end Arxiv.«2501.03234».ThetaRelativeReciprocalPrefixes
#print axioms Arxiv.«2501.03234».ThetaRelativeReciprocalPrefixes.interval
