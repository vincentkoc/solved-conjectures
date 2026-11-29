import ThetaExtremeHardySigns
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Explicit reduced progressions with opposite signed extreme-row sums inside 1 mod 8. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaExtremeHardyProgressions
open ThetaHardyExtremeCutoff ThetaSignedExtremeSpectrum ThetaExtremeHardySigns
open ThetaRowLabelPacking (cap)
open ThetaEvenRowTransfer ThetaSignedRowRemainder

def oddProduct (H : ℕ) := ∏ n ∈ range H, (2*n+1)
def modulus (H : ℕ) := 8*(oddProduct H)^2
def residue (H : ℕ) (neg : Bool) := if neg then 2*(oddProduct H)^2-1 else 1

lemma product_odd (H : ℕ) : oddProduct H%2=1 := by
  induction H with
  | zero => simp [oddProduct]
  | succ H ih =>
    unfold oddProduct at *
    rw [prod_range_succ,Nat.mul_mod,ih]
    omega

lemma member_divides {b H : ℕ} (hb : b ∈ Icc 1 H) (ho : b%2=1) : b ∣ oddProduct H := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hb
  have hi : b/2 ∈ range H := mem_range.mpr (by omega)
  have hd := dvd_prod_of_mem (fun n : ℕ => 2*n+1) hi
  rwa [show 2*(b/2)+1=b by omega] at hd

lemma residue_eight (H : ℕ) (neg : Bool) : residue H neg%8=1 := by
  cases neg with
  | false => rfl
  | true =>
    obtain ⟨k,hk⟩ := Nat.odd_iff.mpr (product_odd H)
    unfold residue
    simp only [if_true,hk]
    rw [show 2*(2*k+1)^2=8*(k*k+k)+2 by ring]
    omega

lemma coprime (H : ℕ) (neg : Bool) : (residue H neg).Coprime (modulus H) := by
  have h₂ : (residue H neg).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    have h := residue_eight H neg
    omega))
  have h₈ : (residue H neg).Coprime 8 := h₂.pow_right 3
  unfold modulus
  apply Nat.coprime_mul_iff_right.mpr ⟨h₈,?_⟩
  cases neg with
  | false => simp [residue]
  | true =>
    let d := oddProduct H
    have hd : 0<d := by have := product_odd H;change d%2=1 at this;omega
    change (2*d^2-1).Coprime (d^2)
    let g := (2*d^2-1).gcd (d^2)
    have h₁ : g ∣ 2*d^2-1 := Nat.gcd_dvd_left _ _
    have h₂ : g ∣ 2*d^2 := dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left _ _)
    have h₃ : g ∣ 2*d^2-(2*d^2-1) := Nat.dvd_sub h₂ h₁
    have hpos : 0<2*d^2 := by positivity
    simpa [g,show 2*d^2-(2*d^2-1)=1 by omega] using Nat.dvd_one.mp (show g ∣ 1 by
      rwa [show 2*d^2-(2*d^2-1)=1 by omega] at h₃)

theorem classes {p H : ℕ} {neg : Bool} (h : p ≡ residue H neg [MOD modulus H]) :
    p%8=1 ∧ regular p H neg := by
  have he := h.of_dvd (show 8 ∣ modulus H from dvd_mul_right _ _)
  change p%8=residue H neg%8 at he
  refine ⟨Eq.trans he (residue_eight H neg),?_⟩
  intro b hb ho
  have hd := member_divides hb ho
  have hd' : b ∣ (oddProduct H)^2 := dvd_trans hd (by simp [pow_two])
  have heq := h.of_dvd (hd'.trans (dvd_mul_left ((oddProduct H)^2) 8))
  have hc := (ZMod.natCast_eq_natCast_iff p (residue H neg) b).mpr heq
  rw [hc]
  cases neg with
  | false => simp [residue]
  | true =>
    have hpos : 0<oddProduct H := by have := product_odd H;omega
    have hx : residue H true+1=2*(oddProduct H)^2 := by
      unfold residue
      simp only [if_true]
      have h : 0<2*(oddProduct H)^2 := by positivity
      omega
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd'
    have hh := congrArg (fun n : ℕ => (n : ZMod b)) hx
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,hz,mul_zero] at hh
    exact (eq_neg_iff_add_eq_zero.mpr hh)

theorem oscillation (B : ℝ) : ∃ H : ℕ, 0<H ∧ ∀ neg : Bool,
    (∀ᶠ p : ℕ in atTop, p.Prime → p ≡ residue H neg [MOD modulus H] →
      p%8=1 ∧ B*p < if neg then -observed p H else observed p H) ∧
    ∀ N : ℕ, ∃ p>N, p.Prime ∧ p ≡ residue H neg [MOD modulus H] ∧
      p%8=1 ∧ B*p < if neg then -observed p H else observed p H := by
  have hh : Tendsto (fun L : ℕ => (harmonic L : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun L : ℕ => log (L : ℝ))
    · intro L
      rcases eq_or_ne L 0 with rfl | h
      · simp
      · have hr := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : (0 : ℝ)<L)
          (show (L : ℝ) ≤ (L : ℝ)+1 by linarith)
        exact hr.trans (by simpa using log_add_one_le_harmonic L)
    · exact tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hL,hL',hL''⟩ := ((hh.eventually_ge_atTop 2048).and
    ((hh.eventually_gt_atTop (192*(|B|+1))).and (eventually_ge_atTop 1))).exists
  let H := cap (2*L+1)
  have hH : 0<H := ThetaRowLabelPacking.cap_pos (by omega)
  have hB : B < (harmonic L : ℝ)^2/192 := by
    nlinarith only [hL',le_abs_self B,mul_nonneg (show 0 ≤ (harmonic L : ℝ) by linarith only [hL])
      (show 0 ≤ (harmonic L : ℝ)-1 by linarith only [hL])]
  refine ⟨H,hH,?_⟩
  intro neg
  have hstep : ∀ᶠ p : ℕ in atTop, p.Prime → p ≡ residue H neg [MOD modulus H] →
      p%8=1 ∧ B*p < if neg then -observed p H else observed p H := by
    filter_upwards [eventually_eligible hH,eventually_ge_atTop (H^2*(H+1))] with p hE hsize hp hclass
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨h8,hr⟩ := classes hclass
    have hq := quantitative (L:=L) (by omega : p%2=1) hL'' hL hE hsize neg hr
    change (p : ℝ)*(harmonic L : ℝ)^2/192 ≤ _ at hq
    have hsm := mul_lt_mul_of_pos_right hB (Nat.cast_pos.mpr hp.pos : (0 : ℝ)<p)
    exact ⟨h8,(by linarith only [hsm] : B*p < (p : ℝ)*(harmonic L : ℝ)^2/192).trans_le hq⟩
  refine ⟨hstep,?_⟩
  intro N
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp hstep
  have hm : modulus H ≠ 0 := by
    have hd : 0<oddProduct H := by have := product_odd H;omega
    unfold modulus
    positivity
  obtain ⟨p,hp,hprime,hc⟩ := Nat.forall_exists_prime_gt_and_modEq (max N N₀) hm (coprime H neg)
  exact ⟨p,lt_of_le_of_lt (le_max_left ..) hp,hprime,hc,hN p (by omega) hprime hc⟩

#print axioms classes
#print axioms oscillation
end Arxiv.«2501.03234».ThetaExtremeHardyProgressions
