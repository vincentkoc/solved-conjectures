import ThetaFourthMomentSignEnvelope
import ThetaAffinePrefixEnvelope

/-! A length-sensitive additive error for the long denominator strip of the original theta sum. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaFourthMomentDenominatorStrip
open ThetaCotangentTriangle (weight weight_pos weight_antitone)
open ThetaReciprocalCutoff (weight_le weight_mass)
open ThetaNondivisibleCone (nondivSign strip full_strip)
open ThetaFourthMomentSignEnvelope (fixedCost rate harmonic_nonneg)
variable {p : ℕ} [Fact p.Prime]

def price (p J : ℕ) (R : ℝ) := fixedCost p/(2*J+1)+rate p R*(1+(harmonic (p/2):ℝ))

omit [Fact p.Prime] in
lemma rate_nonneg {R : ℝ} (hR : 0≤R) : 0≤rate p R := by
  unfold rate
  have := harmonic_nonneg (p/2)
  positivity

theorem column {J k : ℕ} (hp : p%2=1) (jpos : 0<J) (hJ : J≤p/2) (hk : k<p/2)
    {R : ℝ} (rpos : 0≤R) (sc : 6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3≤R^4*(J:ℝ)^3) :
    |∑ j∈Ico J (p/2),weight p (2*j+1)*(nondivSign p (2*j+1) (2*k+1):ℝ)|≤(p:ℝ)*price p J R := by
  let w (i : ℕ) := weight p (2*(J+i)+1)
  let g (i : ℕ) : ℝ := nondivSign p (2*(J+i)+1) (2*k+1)
  have P : 0≤fixedCost p := by dsimp [fixedCost];positivity
  have E := rate_nonneg (p:=p) rpos
  have D : 0≤fixedCost p+rate p R*J := by positivity
  by_cases lt : J<p/2
  · rw [sum_Ico_eq_sum_range]
    have W := ThetaAffinePrefixEnvelope.weighted w g (n:=p/2-J) D
      (weight_pos (by omega) (by dsimp [w];omega)).le
      (fun i hi => (weight_pos (by omega) (by omega)).le)
      (fun i hi => weight_antitone (by omega) (by omega) (by omega))
      (fun n hn => ThetaFourthMomentSignEnvelope.original hp jpos (by omega) hk rpos sc)
    have first : w 0≤(p:ℝ)/(2*J+1) := by simpa only [w,Nat.add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using weight_le (p:=p) (u:=2*J+1) (by omega) (by omega)
    have mass : (∑ i∈range (p/2-J),w i)≤(p:ℝ)*harmonic (p/2) := by
      rw [show (∑ i∈range (p/2-J),w i)=∑ j∈Ico J (p/2),weight p (2*j+1) by rw [sum_Ico_eq_sum_range]]
      apply le_trans _ (weight_mass (p:=p) le_rfl)
      apply sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
      intro j h _
      exact (weight_pos (by omega) (by have := mem_range.mp h;omega)).le
    apply W.trans ((add_le_add (mul_le_mul_of_nonneg_left first D) (mul_le_mul_of_nonneg_left mass E)).trans ?_)
    unfold price
    have base : (J:ℝ)*((p:ℝ)/(2*J+1))≤p := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [mul_nonneg (Nat.cast_nonneg J : (0:ℝ)≤J) (Nat.cast_nonneg p : (0:ℝ)≤p),(Nat.cast_nonneg p : (0:ℝ)≤p)]
    nlinarith only [mul_le_mul_of_nonneg_left base E,
      show fixedCost p*((p:ℝ)/(2*J+1))=(p:ℝ)*(fixedCost p/(2*J+1)) by ring]
  · rw [Ico_eq_empty_of_le (by omega : p/2≤J),sum_empty,abs_zero]
    unfold price
    have := harmonic_nonneg (p/2)
    positivity

theorem strip_error {p J : ℕ} [Fact p.Prime] (hp : p%2=1) (jpos : 0<J) (hJ : J≤p/2)
    {R : ℝ} (rpos : 0≤R) (sc : 6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3≤R^4*(J:ℝ)^3) :
    |ThetaDivisibleDiagonal.offDiagonal p-strip p J|≤2*(p:ℝ)*harmonic (p/2)*price p J R := by
  rw [full_strip]
  let w (j : ℕ) := weight p (2*j+1)
  let g (j k : ℕ) : ℝ := nondivSign p (2*j+1) (2*k+1)
  let E := (p:ℝ)*price p J R
  have P : 0≤fixedCost p := by unfold fixedCost;positivity
  have Er := rate_nonneg (p:=p) rpos
  have Hh := harmonic_nonneg (p/2)
  have hE : 0≤E := by dsimp [E,price];positivity
  have hpr : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  change |2/(p:ℝ)*(∑ j ∈ range (p/2), w j*∑ k ∈ range (p/2), w k*g j k) -
    2/(p:ℝ)*(∑ j ∈ range J, w j*∑ k ∈ range (p/2), w k*g j k)| ≤ _
  rw [← mul_sub,← sum_Ico_eq_sub _ hJ,abs_mul,abs_of_nonneg (by positivity : 0≤2/(p:ℝ))]
  have hswap : ∑ j ∈ Ico J (p/2), w j*∑ k ∈ range (p/2), w k*g j k =
      ∑ k ∈ range (p/2), w k*∑ j ∈ Ico J (p/2), w j*g j k := by
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro k _
    apply sum_congr rfl; intro j _; ring
  rw [hswap]
  have H : |∑ k ∈ range (p/2), w k*∑ j ∈ Ico J (p/2), w j*g j k| ≤
      ((p:ℝ)*harmonic (p/2))*E := by
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (weight_mass (le_refl (p/2))) hE)
    rw [sum_mul]; apply sum_le_sum; intro k hk
    have hlt := mem_range.mp hk
    have hw : 0≤w k := (ThetaCotangentTriangle.weight_pos (by omega) (by omega)).le
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (column hp jpos hJ hlt rpos sc) hw
  apply (mul_le_mul_of_nonneg_left H (by positivity : 0≤2/(p:ℝ))).trans
  dsimp only [E];apply le_of_eq;field_simp


end Arxiv.«2501.03234».ThetaFourthMomentDenominatorStrip
#print axioms Arxiv.«2501.03234».ThetaFourthMomentDenominatorStrip.column
#print axioms Arxiv.«2501.03234».ThetaFourthMomentDenominatorStrip.strip_error
