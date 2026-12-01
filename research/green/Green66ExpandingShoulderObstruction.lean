import Green66QuantifiedShellReturns

/-! A finite, height-bounded obstruction for all the first H² rows of a square shell. -/

namespace Green66ExpandingShoulderObstruction
open Green66QuantifiedShellReturns Real

theorem scale {X U T W : ℕ} (id : X=U^2-1)
    (eqn : 2*(U:ℝ)=(T:ℝ)^2-4*W) :
    sqrt 2*(X:ℝ)^(1/4:ℝ) ≤ T := by
  have xle : (X:ℝ) ≤ (U:ℝ)^2 := by exact_mod_cast (id ▸ Nat.sub_le (U^2) 1)
  have c := rpow_le_rpow (Nat.cast_nonneg _) xle (by norm_num : (0:ℝ)≤1/4)
  have su : ((U:ℝ)^2)^(1/4:ℝ) = sqrt U := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _),sqrt_eq_rpow]
    norm_num
  rw [su] at c
  have v : sqrt 2*sqrt U ≤ (T:ℝ) := by
    rw [← sqrt_mul (by norm_num : (0:ℝ)≤2),sqrt_le_iff]
    exact ⟨Nat.cast_nonneg _,by linarith [show 0 ≤ (W:ℝ) from Nat.cast_nonneg _]⟩
  exact (mul_le_mul_of_nonneg_left c (sqrt_nonneg _)).trans v

theorem witness {D H : ℕ} (d : 4≤D) (h : 1≤H) :
    ∃ U X : ℕ, H^2+1≤U ∧ X=U^2-1 ∧
      X ≤ (multiplier D H*(4*D*H)^(H^2))^4 ∧
      ∀ j : ℕ, 1≤j → j≤H^2 → ∀ y : ℕ, (U-j)^2+y^2≤X →
        (2-6/(D:ℝ))*sqrt 2*(X:ℝ)^(1/4:ℝ) ≤ (X:ℝ)-(((U-j)^2+y^2:ℕ):ℝ) := by
  obtain ⟨q,qp,cap,phase⟩ := parameters d h
  let W := D*(H^4+2)*q
  let T := multiplier D H*q
  let U := axis D H W
  let X := U^2-1
  have wp : 0<W := by dsimp [W]; positivity
  have ularge : H^2+1≤U := axis_large d h wp
  have up : 1≤U := by omega
  have ts : (T:ℝ)=2*(D:ℝ)*H*W := by dsimp [W,T,multiplier]; push_cast; ring
  have eqn : 2*(U:ℝ)=(T:ℝ)^2-4*W := by rw [ts]; exact axis_identity d h wp
  have ux : (X:ℝ)=(U:ℝ)^2-1 := by
    have a : 1≤U^2 := Nat.one_le_pow _ _ up
    simp only [X,Nat.cast_sub a,Nat.cast_pow,Nat.cast_one]
  have ucap : U≤T^2 := by
    have a : (U:ℝ) ≤ (T:ℝ)^2 := by linarith [show 0 ≤ (W:ℝ) from Nat.cast_nonneg _,show 0 ≤ (U:ℝ) from Nat.cast_nonneg _]
    exact_mod_cast a
  have xcap : X ≤ (multiplier D H*(4*D*H)^(H^2))^4 := by
    have b := Nat.pow_le_pow_left (Nat.mul_le_mul_left (multiplier D H) cap) 4
    calc
      _ ≤ U^2 := Nat.sub_le _ _
      _ ≤ (T^2)^2 := Nat.pow_le_pow_left ucap 2
      _ = T^4 := by ring
      _ ≤ _ := b
  refine ⟨U,X,ularge,rfl,xcap,?_⟩
  intro j j1 jh y fits
  have ju : j≤U := by omega
  have rr : (X:ℝ)-((U-j:ℕ):ℝ)^2=(T:ℝ)^2*j-4*j*W-(j:ℝ)^2-1 := by
    rw [ux,Nat.cast_sub ju]
    nlinarith only [congrArg (fun a : ℝ => a*j) eqn]
  have f : (y:ℝ)^2 ≤ (T:ℝ)^2*j-4*j*W-(j:ℝ)^2-1 := by
    rw [← rr]; have fc : ((U-j:ℕ):ℝ)^2+(y:ℝ)^2 ≤ X := by exact_mod_cast fits
    linarith
  have dn : (4:ℝ)≤D := by exact_mod_cast d
  have hn : (1:ℝ)≤H := by exact_mod_cast h
  have wn : (0:ℝ)<W := by exact_mod_cast wp
  have room : (j:ℝ)^2+1≤(T:ℝ)/D := by
    have jj := Nat.pow_le_pow_left jh 2
    have b : j^2+1 ≤ H^4+2 := by rw [← pow_mul] at jj; norm_num at jj; omega
    have wmin : H^4+2 ≤ W := by
      dsimp [W]
      calc
        _ ≤ D*(H^4+2) := by nlinarith only [Nat.mul_le_mul_right (H^4+2) (by omega : 1≤D)]
        _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (D*(H^4+2)) (by omega : 1≤q)]
    have jW : (j:ℝ)^2+1≤W := by exact_mod_cast b.trans wmin
    rw [ts]; apply (le_div_iff₀ (by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right jW (by linarith : (0:ℝ)≤D),
      mul_le_mul_of_nonneg_right hn (mul_nonneg (by linarith : (0:ℝ)≤D) wn.le),
      mul_nonneg (by linarith : (0:ℝ)≤D) wn.le]
  obtain ⟨z,hz⟩ := phase j j1 jh
  have bound := Green66ShiftedShoulderBounds.row dn hn wn ts (by exact_mod_cast j1)
    (by exact_mod_cast jh) room hz f
  have t := scale (show X=U^2-1 from rfl) eqn
  have nn : 0 ≤ 2-6/(D:ℝ) := by apply sub_nonneg.mpr; apply (div_le_iff₀ (by linarith)).mpr; linarith
  have goal := mul_le_mul_of_nonneg_left t nn
  push_cast
  linarith only [rr,goal,bound,show (2-6/(D:ℝ))*sqrt 2*(X:ℝ)^(1/4:ℝ) =
    (2-6/(D:ℝ))*(sqrt 2*(X:ℝ)^(1/4:ℝ)) by ring]

#print axioms Green66ExpandingShoulderObstruction.scale
#print axioms Green66ExpandingShoulderObstruction.witness
end Green66ExpandingShoulderObstruction
