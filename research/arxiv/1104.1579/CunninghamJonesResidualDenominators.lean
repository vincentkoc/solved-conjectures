import CunninghamJonesLocalResidueEvaluation

/-! A residual factor of multiplicity below its block length detects a denominator of two. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

theorem strict_power_divisor {g B : Binary} {e : ℕ} (miss : ¬g^e∣B) :
    ∃ k<e, ∃ V : Binary, B=g^k*V ∧ ¬g∣V := by
  induction e generalizing B with
  | zero => simp at miss
  | succ e ih =>
    by_cases div : g∣B
    · obtain ⟨T,rfl⟩ := div
      have miss' : ¬g^e∣T := by
        rintro ⟨S,rfl⟩
        exact miss ⟨S,by rw [pow_succ',mul_assoc]⟩
      obtain ⟨k,lt,V,hV,nd⟩ := ih miss'
      exact ⟨k+1,Nat.succ_lt_succ lt,V,by rw [hV,pow_succ',mul_assoc],nd⟩
    · exact ⟨0,Nat.zero_lt_succ _,B,by simp,div⟩

theorem norm_eq_above_half {z : Dyadic} (zp : ‖z‖≤1) {A B : ℤ[X]}
    (same : A.map (reduction 1)=B.map (reduction 1))
    (big : (2:ℝ)⁻¹<‖atRoot z B‖) : ‖atRoot z A‖=‖atRoot z B‖ := by
  have delta := congruent_eval same zp
  rw [map_sub] at delta
  have small : ‖atRoot z A-atRoot z B‖<‖atRoot z B‖ :=
    (by simpa [radius] using delta : ‖atRoot z A-atRoot z B‖≤(2:ℝ)⁻¹).trans_lt big
  calc
    ‖atRoot z A‖=‖(atRoot z A-atRoot z B)+atRoot z B‖ := by rw [sub_add_cancel]
    _ = _ := (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm small.ne).trans (max_eq_right small.le)

theorem residual_power_obstruction {z : Dyadic} (zp : ‖z‖≤1) {g : Binary} {e : ℕ}
    (detect : ∀ W : ℤ[X], ‖atRoot z W‖<1 ↔ g∣W.map (reduction 1))
    (scale : 1<e → ‖atRoot z (residueLift g)‖^e=(2:ℝ)⁻¹)
    {W : ℤ[X]} (small : ‖atRoot z W‖≤(2:ℝ)⁻¹) : g^e∣W.map (reduction 1) := by
  by_contra miss
  obtain ⟨k,hk,V,dec,cop⟩ := strict_power_divisor miss
  let U := residueLift g
  let B := residueLift V
  have vunit : ‖atRoot z B‖=1 := by
    apply le_antisymm (integral_eval zp _)
    by_contra! low
    exact cop ((congrArg (fun P : Binary => g∣P) (residueLift_spec V)).mp ((detect B).mp low))
  have big : (2:ℝ)⁻¹<‖atRoot z U‖^k := by
    by_cases zero : k=0
    · norm_num [zero]
    have eq := scale (by omega)
    have low : ‖atRoot z U‖<1 := (detect U).mpr ((congrArg (fun P : Binary => g∣P) (residueLift_spec g)).mpr (dvd_refl g))
    have pos : 0<‖atRoot z U‖ := by
      by_contra! nonpos
      have van : ‖atRoot z U‖=0 := le_antisymm nonpos (norm_nonneg _)
      change ‖atRoot z U‖^e=_ at eq
      rw [van,zero_pow (by omega)] at eq
      norm_num at eq
    rw [← eq]
    exact pow_lt_pow_right_of_lt_one₀ pos low hk
  have mult : ‖atRoot z (U^k*B)‖=‖atRoot z U‖^k := by rw [map_mul,map_pow,norm_mul,norm_pow,vunit,mul_one]
  have same : W.map (reduction 1)=(U^k*B).map (reduction 1) := by
    simpa only [U,B,Polynomial.map_mul,Polynomial.map_pow,residueLift_spec] using dec
  have eq := norm_eq_above_half zp same (mult.symm ▸ big)
  exact (not_lt_of_ge small) ((eq.trans mult).symm ▸ big)

#print axioms residual_power_obstruction
end
end CunninghamChain.JonesFactorCounting
