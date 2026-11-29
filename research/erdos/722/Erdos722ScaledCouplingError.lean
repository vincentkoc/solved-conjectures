import Erdos722CriticalMeanDecay

/-! A dimension-free coupling estimate after normalization by the permutation and block-image counts. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

def exposureConstant (t : ℕ) : ℝ :=
  2*(2*t:ℝ)^2+((2*t)^2*tailConstant t 0+tailConstant t 1:ℕ)

theorem scaled_coupling_error {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) (ht : 0<t)
    (large : 4*(2*t)≤v) (small : overlapMean (2*t) D T≤1) :
    (v:ℝ)*(couplingError D T/((v.choose (2*t):ℝ)*Fintype.card (Perm (Fin v)))) ≤ exposureConstant t := by
  let k := 2*t
  let K : ℝ := v.choose k
  let G : ℝ := Fintype.card (Perm (Fin v))
  let μ := overlapMean k D T
  let C : ℝ := (k^2*tailConstant t 0+tailConstant t 1:ℕ)
  have kp : 0<K := by dsimp [K,k]; exact_mod_cast Nat.choose_pos (show 2*t≤v by omega)
  have gp : 0<G := by dsimp [G]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Perm (Fin v)))
  have mu : 0≤μ := by dsimp [μ,overlapMean]; positivity
  have sz : (D.card:ℝ)*T.card=μ*K := by exact (div_mul_cancel₀ ((D.card:ℝ)*T.card) kp.ne').symm
  have sm : μ≤1 := small
  have cnt : (∑ g : Perm (Fin v),(common D T g:ℝ))=μ*G := mean_identity d.1 e.1 (by dsimp [k]; omega)
  have raw := critical_coupling_error d e ht large
  push_cast at raw
  change (v:ℝ)*(couplingError D T/(K*G))≤_
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos kp gp)]
  calc
    _ ≤ 2*(k:ℝ)^2*((D.card:ℝ)*T.card)*(∑ g : Perm (Fin v),(common D T g:ℝ))+C*((D.card:ℝ)*T.card)*G := by
      dsimp [k,C]
      push_cast
      convert raw using 1
      ring
    _ = (μ*(2*(k:ℝ)^2*μ+C))*(K*G) := by rw [cnt,sz]; ring
    _ ≤ (1*(2*(k:ℝ)^2*1+C))*(K*G) := by
      apply mul_le_mul_of_nonneg_right _ (mul_pos kp gp).le
      apply mul_le_mul sm _ (by dsimp [C]; positivity) (by norm_num)
      exact add_le_add_left (mul_le_mul_of_nonneg_left sm (by positivity : 0≤2*(k:ℝ)^2)) _
    _ = _ := by simp [exposureConstant,C,k]

#print axioms exposureConstant
#print axioms scaled_coupling_error
end
end Erdos722.PoissonOverlap