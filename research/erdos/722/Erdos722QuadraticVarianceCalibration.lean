import Erdos722PartialTargetCapacity
import Erdos722QuadraticLowerExponent

/-! Uniform local variance and mean estimates in the quadratic tower. -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

private theorem twice_pairs {q r : ℕ} (hr : r+1≤q) :
    2*(((q-r).choose 2:ℕ):ℝ)=((q:ℝ)-r)*((q:ℝ)-r-1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (q-r) 2
  norm_num [Nat.descFactorial_succ,Nat.factorial] at h
  have cast : (((q-r-1)*(q-r):ℕ):ℝ)=2*(((q-r).choose 2:ℕ):ℝ) := by exact_mod_cast h
  rw [←cast,Nat.cast_mul,Nat.cast_sub (by omega : 1≤q-r),Nat.cast_sub (by omega : r≤q),Nat.cast_one]
  ring

theorem local_variance_constants {q : ℕ} (hq : 64≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1)) :
    let C : ℝ := (q-2).choose 2
    let P : ℝ := (q-7).choose 2
    let A : ℝ := M.pattern.card
    0<C ∧ 0<P ∧ 0≤1/P-1/C ∧ A*(1/P-1/C)≤1 ∧ (q:ℝ)/64≤A/C ∧ A/C≤q := by
  let C : ℝ := (q-2).choose 2
  let P : ℝ := (q-7).choose 2
  let A : ℝ := M.pattern.card
  have qr : (64:ℝ)≤q := by exact_mod_cast hq
  have cp : 0<C := by dsimp only [C];exact_mod_cast Nat.choose_pos (by omega : 2≤q-2)
  have pp : 0<P := by dsimp only [P];exact_mod_cast Nat.choose_pos (by omega : 2≤q-7)
  have c : 2*C=((q:ℝ)-2)*((q:ℝ)-2-1) := twice_pairs (r:=2) (by omega)
  have p : 2*P=((q:ℝ)-7)*((q:ℝ)-7-1) := twice_pairs (r:=7) (by omega)
  have count := design_size M.inner
  simp only [Fintype.card_fin,show (5:ℕ).choose 3=10 by decide] at count
  have a : 60*A=(q:ℝ)^3-q := by
    have b : A*10=(((q+1).choose 3:ℕ):ℝ) := by dsimp only [A];exact_mod_cast count
    linarith only [b,size_three (q:=q) (by omega)]
  have gap : C-P=5*(q:ℝ)-25 := by linarith only [c,p]
  have positive : P≤C := by linarith only [gap,qr]
  have pos := sub_nonneg.mpr (one_div_le_one_div_of_le pp positive)
  have qq := mul_nonneg (sub_nonneg.mpr qr) (show (0:ℝ)≤q by positivity)
  have pmin : (q:ℝ)^2/3≤P := by nlinarith only [p,qq,qr]
  have product := mul_le_mul (pmin.trans positive) pmin (by positivity) cp.le
  have agap := mul_le_mul_of_nonneg_left (by linarith only [gap] : C-P≤5*(q:ℝ)) (show 0≤A from Nat.cast_nonneg _)
  have scale := congrArg (fun x : ℝ => x*(q:ℝ)) a
  have cost : A*(C-P)≤P*C := by nlinarith only [product,agap,scale,sq_nonneg (q:ℝ)]
  have qC := congrArg (fun x : ℝ => x*(q:ℝ)) c
  have qbig := mul_nonneg (sub_nonneg.mpr qr) (sq_nonneg (q:ℝ))
  refine ⟨cp,pp,pos,?_,(div_le_div_iff₀ (by norm_num) cp).mpr ?_,(div_le_iff₀ cp).mpr ?_⟩
  · rw [div_sub_div _ _ pp.ne' cp.ne',one_mul,mul_one,←mul_div_assoc,div_le_one (mul_pos pp cp)]
    exact cost
  · nlinarith only [qC,a,qq,qbig,qr]
  · nlinarith only [qC,a,qq,qbig,qr]

#print axioms local_variance_constants
end
end Erdos722.BlockRefinements
