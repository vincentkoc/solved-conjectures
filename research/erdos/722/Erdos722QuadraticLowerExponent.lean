import Erdos722SteinerLowerDeviation
import Erdos722QuadraticTowerCounts

/-! The lower-deviation exponent has the scale of the number of carriers. -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

private theorem twice_choose {q r : ℕ} (hr : r+1≤q) :
    2*(((q-r).choose 2:ℕ):ℝ)=((q:ℝ)-r)*((q:ℝ)-r-1) := by
  have eq := Nat.descFactorial_eq_factorial_mul_choose (q-r) 2
  norm_num [Nat.descFactorial_succ,Nat.factorial] at eq
  have h : (((q-r-1)*(q-r):ℕ):ℝ)=2*(((q-r).choose 2:ℕ):ℝ) := by exact_mod_cast eq
  rw [←h,Nat.cast_mul,Nat.cast_sub (by omega : 1≤q-r),Nat.cast_sub (by omega : r≤q),Nat.cast_one]
  ring

theorem carrier_exponent {q : ℕ} (hq : 64≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1)) :
    (M.master.card:ℝ)/20≤M.fullMean/(4*M.momentRatio) := by
  let C := (((q-2).choose 2:ℕ):ℝ)
  let P := (((q-7).choose 2:ℕ):ℝ)
  let A : ℝ := M.pattern.card
  have q64 : (64:ℝ)≤q := by exact_mod_cast hq
  have cp : 0<C := by dsimp only [C];exact_mod_cast Nat.choose_pos (by omega : 2≤q-2)
  have pp : 0<P := by dsimp only [P];exact_mod_cast Nat.choose_pos (by omega : 2≤q-7)
  have nC : 2*C=((q:ℝ)-2)*((q:ℝ)-2-1) := twice_choose (r:=2) (by omega)
  have nP : 2*P=((q:ℝ)-7)*((q:ℝ)-7-1) := twice_choose (r:=7) (by omega)
  have count := design_size M.inner
  simp only [Fintype.card_fin,show (5:ℕ).choose 3=10 by decide] at count
  have eq : A*10=(((q+1).choose 3:ℕ):ℝ) := by dsimp only [A];exact_mod_cast count
  have three := size_three (q:=q) (by omega)
  have aq : A*60=(q:ℝ)^3-q := by linarith only [three,eq]
  have quad := mul_nonneg (sub_nonneg.mpr q64) (sq_nonneg (q:ℝ))
  have enough : C≤A := by nlinarith only [quad,nC,aq,sq_nonneg ((q:ℝ)-1),q64]
  have relative : C≤4*P := by nlinarith only [nC,nP,sq_nonneg ((q:ℝ)-32),q64]
  have width : C*(1+A/P)≤5*A := by
    rw [mul_add,mul_one,←mul_div_assoc]
    have h : C*A/P≤4*A := (div_le_iff₀ pp).mpr (by
      have := mul_le_mul_of_nonneg_right relative (show 0≤A from Nat.cast_nonneg _)
      linarith only [this])
    linarith only [h,enough]
  have h₁ : q+1-3=q-2 := by omega
  have h₂ : q+1-5-3=q-7 := by omega
  unfold Model.fullMean Model.momentRatio
  rw [h₁,h₂]
  change (M.master.card:ℝ)/20≤((M.master.card:ℝ)*A/C)/(4*(1+A/P))
  have den : 0<1+A/P := by dsimp only [A];positivity
  rw [div_div,div_le_div_iff₀ (by norm_num) (mul_pos cp (mul_pos (by norm_num) den))]
  have cost := mul_le_mul_of_nonneg_left width (Nat.cast_nonneg M.master.card)
  linarith only [cost]

#print axioms carrier_exponent
end
end Erdos722.BlockRefinements