import ThetaPrimitiveTraceError

/-! First moment at one over primitive odd characters of any nonzero modulus. -/
namespace Arxiv.«2501.03234».ThetaPrimitiveFirstMoment
open Finset Complex DirichletCharacter ThetaPrimitiveMomentLower
noncomputable section
variable {q : ℕ} [NeZero q]

theorem finite {K : ℕ} (hK : 2≤K) :
    ‖(∑ χ∈good q,LFunction χ 1)-((good q).card:ℂ)‖≤
      (good q).card*((q:ℝ)/K)+2*(harmonic K:ℝ)*q.divisors.card := by
  classical
  let P := fun χ : DirichletCharacter ℂ q => ∑ n∈range K,χ (n:ZMod q)/(n:ℂ)
  have approx : ‖(∑ χ∈good q,LFunction χ 1)-(∑ χ∈good q,P χ)‖≤(good q).card*((q:ℝ)/K) := by
    rw [←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    calc _ ≤ ∑ _χ∈good q,(q:ℝ)/K := by
          apply sum_le_sum;intro χ hχ
          exact ThetaCharacterHarmonicLimit.harmonic_error χ (ThetaOddCharacterMean.ne_one ((mem_good _).mp hχ).1) (by omega)
         _ = _ := by simp
  have split (χ : DirichletCharacter ℂ q) :
      P χ=1+∑ n∈Ico 2 K,χ (n:ZMod q)/(n:ℂ) := by
    unfold P
    rw [←sum_range_add_sum_Ico _ hK]
    norm_num [Finset.sum_range_succ]
  have hP : (∑ χ∈good q,P χ)-((good q).card:ℂ)=
      ∑ n∈Ico 2 K,(∑ χ∈good q,χ (n:ZMod q))/(n:ℂ) := by
    simp_rw [split]
    rw [sum_add_distrib,sum_comm (s:=good q) (t:=Ico 2 K)]
    simp only [sum_const,nsmul_eq_mul,mul_one,add_sub_cancel_left,sum_div]
  have tail := ThetaPrimitiveTraceError.tail q K
  have hd : 2*‖(∑ χ∈good q,P χ)-((good q).card:ℂ)‖≤4*(harmonic K:ℝ)*q.divisors.card := by
    rw [hP]
    simpa only [mul_div_assoc,←mul_sum,norm_mul,Complex.norm_ofNat] using tail
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add approx (by linarith only [hd]))

theorem error (hq : 2≤q) :
    ‖(∑ χ∈good q,LFunction χ 1)-((good q).card:ℂ)‖≤1+2*(1+2*Real.log q)*q.divisors.card := by
  have hc : (good q).card≤q := by
    have h := card_le_univ (good q)
    rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity ℂ] at h
    exact h.trans (Nat.totient_le q)
  have hp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h₁ : ((good q).card:ℝ)*((q:ℝ)/(q^2:ℕ))≤1 := by
    push_cast
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq
    field_simp
  have h₂ := harmonic_le_one_add_log (q^2)
  rw [Nat.cast_pow,Real.log_pow] at h₂
  apply (finite (by nlinarith : 2≤q^2)).trans
  exact add_le_add h₁ (by gcongr;exact_mod_cast h₂)

#print axioms finite
#print axioms error
end
end Arxiv.«2501.03234».ThetaPrimitiveFirstMoment
