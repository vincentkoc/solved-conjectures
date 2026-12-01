import Green66ExpandingShoulderObstruction
import Green66GreedyUpperCoefficient
import Green66ShellHeightBudget

/-! Every subcritical logarithmic window of near-axis rows has the sharp greedy coefficient. -/

namespace Green66SharpAxisWindows
open Filter Real Green66ExpandingShoulderObstruction Green66ShellHeightBudget

theorem axis_sqrt {U X : ℕ} (u : 1 ≤ U) (id : X=U^2-1) : X.sqrt+1=U := by
  have q : 1 ≤ U^2 := Nat.one_le_pow _ _ u
  have v : X+1=U^2 := by omega
  have xle := Nat.sqrt_le X
  have xgt := Nat.lt_succ_sqrt X
  have first : X.sqrt<U := by
    by_contra! h
    have p := Nat.mul_self_le_mul_self h
    nlinarith only [v,xle,p]
  have second : U ≤ X.sqrt+1 := by
    by_contra! h
    have p := Nat.mul_self_lt_mul_self h
    nlinarith only [v,xgt,p]
  omega

theorem choose_precision {γ : ℝ} (hg : γ<2*sqrt 2) :
    ∃ D : ℕ, 4 ≤ D ∧ γ < (2-6/(D:ℝ))*sqrt 2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (6*sqrt 2/(2*sqrt 2-γ))
  let D := n+4
  have d : 4 ≤ D := by dsimp [D]; omega
  have dp : (0:ℝ)<D := by exact_mod_cast (by omega : 0<D)
  have gap : 0<2*sqrt 2-γ := by linarith
  have l : 6*sqrt 2/(2*sqrt 2-γ) < D := hn.trans_le (by exact_mod_cast (by dsimp [D]; omega : n ≤ D))
  have h := (div_lt_iff₀ gap).mp l
  refine ⟨D,d,?_⟩
  have a : 6/(D:ℝ)*sqrt 2 < 2*sqrt 2-γ := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ dp]
    nlinarith only [h]
  linarith

theorem obstruction (γ : ℝ) (hg : γ<2*sqrt 2) (X₀ : ℕ) :
    ∃ X : ℕ, X₀ ≤ X ∧ X+1=(X.sqrt+1)^2 ∧
      ∀ a b : ℕ, a ≤ X.sqrt → ((X.sqrt+1-a:ℕ):ℝ)*log (log X) ≤ log X/2 →
        a^2+b^2 ≤ X → γ*(X:ℝ)^(1/4:ℝ) < (X:ℝ)-((a^2+b^2:ℕ):ℝ) := by
  obtain ⟨D,d,prec⟩ := choose_precision hg
  have eventual := eventual_bound D (by omega)
  have big := eventually_atTop.1 eventual
  obtain ⟨H₀,big⟩ := big
  let H := max H₀ (X₀+8)
  have hh : H₀ ≤ H := le_max_left _ _
  have hN : X₀+8 ≤ H := le_max_right _ _
  have h : 1 ≤ H := by omega
  obtain ⟨U,X,upper,id,cap,loss⟩ := witness d h
  have u : 1 ≤ U := by omega
  have us := axis_sqrt u id
  have xH : H^2 ≤ X := by
    have u2 := Nat.one_le_pow 2 U u
    have sq := Nat.pow_le_pow_left upper 2
    nlinarith only [id,Nat.sub_add_cancel u2,sq,sq_nonneg (H:ℤ)]
  have Hsq : H ≤ H^2 := by nlinarith only [Nat.mul_le_mul_right H h]
  have hsmall : X₀ ≤ X := by omega
  have h8 : 8 ≤ X := by omega
  have xl : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have llog : 0<log (log X) := by
    apply log_pos
    apply (lt_log_iff_exp_lt xl).mpr
    have tmp : (8:ℝ) ≤ X := by exact_mod_cast h8
    linarith [Real.exp_one_lt_three]
  have window := big H hh X xH cap
  refine ⟨X,hsmall,?_,?_⟩
  · rw [us,id]; exact Nat.sub_add_cancel (Nat.one_le_pow _ _ u)
  intro a b ha width fits
  let j := U-a
  have posj : 1 ≤ j := by dsimp [j]; omega
  have eqj : U-j=a := by dsimp [j]; omega
  have bound : j ≤ H^2 := by
    rw [us] at width
    have r : (j:ℝ) ≤ (H:ℝ)^2 := (le_of_mul_le_mul_right (width.trans window) llog)
    exact_mod_cast r
  have bad := loss j posj bound b (by rwa [eqj])
  rw [eqj] at bad
  exact (mul_lt_mul_of_pos_right prec (rpow_pos_of_pos xl _)).trans_le bad

#print axioms Green66SharpAxisWindows.axis_sqrt
#print axioms Green66SharpAxisWindows.choose_precision
#print axioms Green66SharpAxisWindows.obstruction
end Green66SharpAxisWindows
