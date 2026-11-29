import ThetaCotangentRectangle
import ThetaRectanglePowerBudget
import ThetaDiagonalConstant

/-! A finite error bound for a rectangular rational sum at the original prime. -/
namespace Arxiv.«2501.03234».ThetaRectanglePrimeBound
open Real Filter ThetaArithmeticRectangle ThetaCotangentRectangle ThetaNondivisibleCone
open ThetaReciprocalCutoff ThetaHorizontalBlockMoment ThetaDivisibleDiagonal ThetaRectangleScales
noncomputable section

def residual (p J K : ℕ) :=
  (S p:ℝ)/p-divisibleDiagonal p/p-8/π^2*(rational p J K:ℝ)

theorem finite {p J K : ℕ} [Fact p.Prime] (hp : p%2=1) (hJ : J≤p/2) (hK : K≤p/2)
    {B : ℝ} (hB : 0≤B) (bound : ∀ a b : ZMod p,b≠0 → ‖kloosterman a b‖≤B) :
    |residual p J K| ≤
       2*(kernelDiscrepancy p B+2*(p.sqrt:ℝ))*(harmonic (p/2):ℝ)/(2*J+1)
       +4*(divisorMax p:ℝ)*(2*(harmonic (p/2):ℝ))^2/(2*K+1)+2*(J:ℝ)*K/p := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h₁ := denominator_cutoff_of_kernel hB bound hp hJ
  have h₂ := strip_error hJ hK
  have h₃ := linear_error (Fact.out : p.Prime).pos hJ hK
  have H := ((abs_sub_le (offDiagonal p) (rectangle p J K) _).trans
    (add_le_add ((abs_sub_le _ (strip p J) _).trans (add_le_add h₁ h₂)) h₃))
  rw [residual,S_eq_diagonal_add_offDiagonal hp,
    show (divisibleDiagonal p+offDiagonal p)/p-divisibleDiagonal p/p-8/π^2*(rational p J K:ℝ)
      =(offDiagonal p-(8*p/π^2)*(rational p J K:ℝ))/p by field_simp;ring,abs_div,abs_of_pos hp']
  apply (div_le_div_of_nonneg_right H hp'.le).trans_eq
  field_simp

theorem power_bound {p : ℕ} [Fact p.Prime] (hp : p%2=1) {e a b s : ℝ}
    (he : 1/2≤e) (ha : 0≤a) (ha' : a<1) (hb : 0≤b) (hb' : b<1)
    (hH : 1+(harmonic (p/2):ℝ)≤(p:ℝ)^s) (hD : (divisorMax p:ℝ)≤(p:ℝ)^s)
    (bound : ∀ h k : ZMod p,k≠0 → ‖kloosterman h k‖≤2*(p:ℝ)^e) :
    |residual p (cutoff p a) (cutoff p b)| ≤
      12*(p:ℝ)^(e+3*s-a)+16*(p:ℝ)^(3*s-b)+2*(p:ℝ)^(a+b-1) := by
  have H := (Fact.out : p.Prime).one_lt
  exact (finite hp (radius H ha ha').1 (radius H hb hb').1 (by positivity) bound).trans
    (ThetaRectanglePowerBudget.budget he ha ha' hb hb' hH hD)

/-- Balanced cutoffs give a power saving around the exact divisible diagonal. -/
theorem balanced {η : ℝ} (hη : 0<η) :
    ∀ᶠ p : ℕ in atTop, p.Prime → _root_.Odd p →
      |residual p (cutoff p (5/6)) (cutoff p (1/12))|≤30*(p:ℝ)^(-1/12+η) := by
  filter_upwards [losses (show 0<η/3 by linarith)] with p hl
  intro hp ho
  let : Fact p.Prime := ⟨hp⟩
  have h := power_bound (Nat.odd_iff.mp ho) (e:=3/4) (a:=5/6) (b:=1/12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl.1 hl.2
    (fun x y hne => kloosterman_bound x y hne)
  rw [show (3/4:ℝ)+3*(η/3)-5/6= -1/12+η by ring,
    show 3*(η/3)-1/12= -1/12+η by ring,
    show (5/6:ℝ)+1/12-1= -1/12 by norm_num] at h
  have hm : (p:ℝ)^(-1/12:ℝ)≤(p:ℝ)^(-1/12+η) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)
  linarith only [h,hm]

#print axioms finite
#print axioms power_bound
#print axioms balanced
end
end Arxiv.«2501.03234».ThetaRectanglePrimeBound
