import CunninghamJonesAuxiliaryVandermonde

/-! An auxiliary circle inside the unit disk controls evaluation at −2. -/
namespace CunninghamChain.JonesDiscriminant
open Finset

noncomputable def interior (w : ℂ) : ℂ := (-1/2:ℂ)+w/4

theorem interior_separation {k : ℕ} (u : Fin k → ℂ) :
    separation u ≤ (4:ℝ)^(k*k)*separation (interior ∘ u) := by
  classical
  have diff (a b : ℂ) : 4*‖interior a-interior b‖=‖a-b‖ := by
    rw [show interior a-interior b=(a-b)/4 by dsimp [interior];ring,norm_div]
    norm_num
    ring
  let e := fun i j : Fin k => if i<j then ‖u j-u i‖ else 1
  let h := fun i j : Fin k => if i<j then ‖interior (u j)-interior (u i)‖ else 1
  have eh (i j : Fin k) : e i j ≤ 4*h i j := by
    by_cases l : i<j
    · simp only [e,h,if_pos l,diff,le_refl]
    · simp [e,h,l]
  unfold separation
  change (∏ i,∏ j,e i j) ≤ (4:ℝ)^(k*k)*(∏ i,∏ j,h i j)
  calc
    _ ≤ ∏ i,∏ j,4*h i j := prod_le_prod (fun i _ => prod_nonneg (fun j _ => by dsimp [e];split <;> positivity))
      (fun i _ => prod_le_prod (fun j _ => by dsimp [e];split <;> positivity) (fun j _ => eh i j))
    _ = _ := by simp [prod_mul_distrib,←pow_mul]

private theorem two_reflections {z : ℂ} (out : 1≤‖z‖) :
    ‖(-2:ℂ)-z‖ ≤ 2*‖z+(1/2:ℂ)‖ := by
  have id : ‖(-2:ℂ)-z‖^2=4*‖z+(1/2:ℂ)‖^2+3*(1-‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    norm_num
    ring
  nlinarith [norm_nonneg ((-2:ℂ)-z),norm_nonneg (z+(1/2:ℂ)),sq_nonneg (‖z‖-1)]

theorem auxiliary_cross {k : ℕ} (hk : 0<k) {u : Fin k → ℂ}
    (ev : ∀ w : ℂ,(∏ j : Fin k,(w-u j))=w^k-1) {z : ℂ} (out : 1≤‖z‖) :
    ‖(-2:ℂ)-z‖^k ≤ 2^(k+1)*(∏ j : Fin k,‖interior (u j)-z‖) := by
  let a := z+(1/2:ℂ)
  have pp : (∏ j : Fin k,(z-interior (u j)))=a^k-(1/4:ℂ)^k := by
    have point (j : Fin k) : z-interior (u j)=(1/4:ℂ)*(4*a-u j) := by dsimp [interior,a];ring
    simp only [point,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,ev]
    rw [mul_sub,mul_one,←mul_pow,show (1/4:ℂ)*(4*a)=a by ring]
  have val : (∏ j : Fin k,‖interior (u j)-z‖)=‖a^k-(1/4:ℂ)^k‖ := by
    rw [←pp,norm_prod]
    exact prod_congr rfl fun j _ => norm_sub_rev _ _
  have low : 1/2≤‖a‖ := by
    have t := norm_sub_le a (1/2:ℂ)
    rw [show a-(1/2:ℂ)=z by dsimp [a];ring] at t
    norm_num at t
    linarith
  have h2 : (2:ℝ)≤2^k := by exact_mod_cast (Nat.pow_le_pow_right (by decide) hk : 2^1≤2^k)
  have q : 2*(1/4:ℝ)^k ≤ ‖a‖^k := by
    calc
      _ ≤ 2^k*(1/4:ℝ)^k := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1/2:ℝ)^k := by rw [←mul_pow];norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) low _
  have tri := norm_sub_norm_le (a^k) ((1/4:ℂ)^k)
  rw [norm_pow,norm_pow] at tri
  norm_num at tri
  have main : ‖a‖^k ≤ 2*‖a^k-(1/4:ℂ)^k‖ := by linarith
  have b := pow_le_pow_left₀ (norm_nonneg _) (two_reflections out) k
  rw [mul_pow] at b
  rw [val,pow_succ]
  change ‖(-2:ℂ)-z‖^k ≤ _ at b
  exact b.trans (by dsimp only [a] at main ⊢; nlinarith only [mul_le_mul_of_nonneg_left main (by positivity : 0≤(2:ℝ)^k)])

#print axioms auxiliary_cross
end CunninghamChain.JonesDiscriminant
