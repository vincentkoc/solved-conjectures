import ThetaDilationMeanSquare

/-! The signed parity of nonzero modular quotients has small mean-square prefix sums over numerators. -/
namespace Arxiv.«2501.03234».ThetaParityNumeratorEnergy
open Finset ThetaDilationMeanSquare
noncomputable section
variable {p : ℕ}
section
variable [NeZero p]

def parity (x : ZMod p) : ℝ :=
  (if x∈ThetaFourier.odds p then 1 else 0)-(if -x∈ThetaFourier.odds p then 1 else 0)

def coefficient (t : ZMod p) :=
  ThetaFourier.amp (ThetaFourier.odds p) (-t)-ThetaFourier.amp (ThetaFourier.odds p) t

theorem inversion (x : ZMod p) :
    ∑ t∈univ.erase 0,coefficient t*ZMod.stdAddChar (x*t)=(p:ℂ)*(parity x:ℂ) := by
  let A := ThetaFourier.odds p
  have h : (∑ t : ZMod p,ThetaFourier.amp A t*ZMod.stdAddChar (x*t)) =
      ∑ t : ZMod p,ThetaFourier.amp A (-t)*ZMod.stdAddChar ((-x)*t) := by
    simpa only [Equiv.neg_apply,mul_neg,neg_mul] using
      (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun t => ThetaFourier.amp A t*ZMod.stdAddChar (x*t))).symm
  have hzero : coefficient (0:ZMod p)=0 := by simp [coefficient]
  rw [←add_zero (∑ t∈univ.erase 0,coefficient t*ZMod.stdAddChar (x*t)),
    ←show coefficient (0:ZMod p)*ZMod.stdAddChar (x*0)=0 by rw [hzero,zero_mul],sum_erase_add _ _ (mem_univ _)]
  change (∑ t : ZMod p,(ThetaFourier.amp A (-t)-ThetaFourier.amp A t)*ZMod.stdAddChar (x*t))=_
  simp only [sub_mul,sum_sub_distrib,h,ThetaFourier.inversion]
  by_cases hx : x∈A <;> by_cases hn : -x∈A <;> simp_all [parity,A]

theorem mass (hp : p%2=1) :
    (∑ t∈univ.erase (0:ZMod p),‖coefficient t‖)≤2*(p:ℝ)*harmonic (p/2) := by
  let A := ThetaFourier.odds p
  have hn : (∑ t∈univ.erase (0:ZMod p),‖ThetaFourier.amp A (-t)‖)=ThetaFourier.mass A := by
    unfold ThetaFourier.mass
    apply sum_nbij' (fun t => -t) (fun t => -t) <;> simp
  calc _ ≤ ∑ t∈univ.erase (0:ZMod p),(‖ThetaFourier.amp A (-t)‖+‖ThetaFourier.amp A t‖) :=
          sum_le_sum (fun t _ => norm_sub_le ..)
       _ = 2*ThetaFourier.mass A := by rw [sum_add_distrib,hn,two_mul];rfl
       _ ≤ _ := by have h := ThetaFourier.mass_odds hp;dsimp [A];linarith

end
variable [Fact p.Prime]

theorem row (D : Finset (ZMod p)) (x : ZMod p) :
    expansion D coefficient x=(p:ℂ)*∑ d∈D,(parity (d*x):ℂ) := by
  unfold expansion wave
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [←inversion]
  apply sum_congr rfl
  intro t _
  congr 2
  ring

theorem mean_square (hp : p%2=1) (D : Finset (ZMod p)) :
    (∑ x : ZMod p,(∑ d∈D,parity (d*x))^2) ≤
      4*(p:ℝ)*D.card*(harmonic (p/2):ℝ)^2 := by
  have hh := expansion_bound D (coefficient (p:=p))
  have hrow (x : ZMod p) : ‖expansion D coefficient x‖^2 =
      (p:ℝ)^2*(∑ d∈D,parity (d*x))^2 := by
    rw [row,←Complex.ofReal_sum,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [hrow] at hh
  rw [←mul_sum] at hh
  have hn : 0≤∑ t∈univ.erase (0:ZMod p),‖coefficient t‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  have h := hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (mass hp) 2) (by positivity))
  have hp' : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp')).mp
  nlinarith only [h]

#print axioms inversion
#print axioms mean_square
end
end Arxiv.«2501.03234».ThetaParityNumeratorEnergy
