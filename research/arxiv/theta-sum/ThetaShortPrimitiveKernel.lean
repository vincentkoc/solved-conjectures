import ThetaCharacterPolynomialEnergy
import ThetaPrimitiveFirstMoment

/-! Off-diagonal correlation for primitive odd Dirichlet characters of a general modulus. -/
namespace Arxiv.«2501.03234».ThetaShortPrimitiveKernel
open Finset Complex DirichletCharacter ThetaCharacterPolynomialEnergy ThetaPrimitiveMomentLower ThetaPrimitiveTraceBounds
open scoped ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q]
local notation "Char" => DirichletCharacter ℂ q

private theorem weight_pair {d a b c : ℕ} [NeZero d] (hab : a≠b) (hb : 0 < b)
    (hc : (c:ZMod d)*(b:ZMod d)=a) :
    weight d (c:ℤ)+weight d (-(c:ℤ))≤2*(a+b:ℕ) := by
  by_cases h : d≤a+b
  · have hd : (d.totient:ℝ)≤a+b := by exact_mod_cast (Nat.totient_le d).trans h
    unfold weight;split_ifs <;> push_cast <;> linarith [Nat.cast_nonneg a (α:=ℝ),Nat.cast_nonneg b (α:=ℝ)]
  · have had : a < d := by omega
    have hbd : b < d := by omega
    have hp : (c:ZMod d)≠1 := by
      intro eq;rw [eq,one_mul] at hc
      have e := congrArg ZMod.val hc
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt had,Nat.mod_eq_of_lt hbd] at e
      exact hab e.symm
    have hm : -(c:ZMod d)≠1 := by
      intro eq
      have hs : ((a+b:ℕ):ZMod d)=0 := by
        push_cast;rw [←hc,show (c:ZMod d) = -1 by linear_combination -eq];ring
      have e := congrArg ZMod.val hs
      simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_not_ge h),ZMod.val_zero] at e
      omega
    simp [weight,hp,hm];positivity

theorem off_diagonal {a b : ℕ} (hab : a≠b) (hb : 0 < b) :
    ‖corr (good q) a b‖≤(q.divisors.card:ℝ)*(a+b) := by
  classical
  by_cases ha : IsUnit (a:ZMod q)
  · by_cases hbu : IsUnit (b:ZMod q)
    · obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hbu
      let c := ((v⁻¹*u:(ZMod q)ˣ):ZMod q).val
      have hc : (c:ZMod q)=(v⁻¹*u:(ZMod q)ˣ) := ZMod.natCast_zmod_val _
      have prod : (c:ZMod q)*(b:ZMod q)=a := by
        rw [hc,←hv,←hu,←Units.val_mul];congr 1;rw [mul_comm _ u,mul_assoc,inv_mul_cancel,mul_one]
      have ev : corr (good q) a b=∑ χ∈good q,χ ((c:ℤ):ZMod q) := by
        unfold corr;apply sum_congr rfl;intro χ _
        simp only [Int.cast_natCast,hc,Units.val_mul,map_mul,←hu,←hv]
        rw [mul_comm];change star (χ (v:ZMod q))*χ (u:ZMod q)=_
        rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit]
      have H := odd_bound q (c:ℤ)
      rw [norm_mul,Complex.norm_ofNat,←ev] at H
      have costs (x : ℕ×ℕ) (hx : x∈q.divisorsAntidiagonal) :
          weight x.2 (c:ℤ)+weight x.2 (-(c:ℤ))≤2*(a+b:ℕ) := by
        have hd := Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)
        let : NeZero x.2 := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
        apply weight_pair hab hb
        simpa only [map_mul,map_natCast] using congrArg (ZMod.castHom hd (ZMod x.2)) prod
      have B := H.trans (sum_le_sum costs)
      rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (2:ℝ)*(a+b:ℕ)),sum_const,nsmul_eq_mul] at B
      push_cast at B
      linarith only [B]
    · simp [corr,MulChar.map_nonunit _ hbu];positivity
  · simp [corr,MulChar.map_nonunit _ ha];positivity

omit [NeZero q] in
theorem diagonal (C : Finset Char) (a : ℕ) :
    (corr C a a).re≤(C.card:ℝ) := by
  unfold corr;rw [Complex.re_sum]
  calc _ ≤ ∑ _χ∈C,(1:ℝ) := by
          apply sum_le_sum;intro χ _
          simpa only [mul_conj,←Complex.sq_norm,ofReal_re,one_pow] using
            pow_le_pow_left₀ (norm_nonneg _) (χ.norm_le_one (a:ZMod q)) 2
       _ = _ := by simp

#print axioms off_diagonal
#print axioms diagonal
end
end Arxiv.«2501.03234».ThetaShortPrimitiveKernel
