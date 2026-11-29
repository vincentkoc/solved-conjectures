import ThetaPrimitiveConductorTrace
import ThetaLValueMoment

/-! Character correlations in the square of a finite Dirichlet polynomial. -/
namespace Arxiv.«2501.03234».ThetaCharacterPolynomialEnergy
open Finset Complex DirichletCharacter
open scoped ComplexConjugate
noncomputable section
variable {q : ℕ} [NeZero q]
local notation "Char" => DirichletCharacter ℂ q

def corr (C : Finset Char) (a b : ℕ) : ℂ := ∑ χ∈C,χ (a:ZMod q)*conj (χ (b:ZMod q))

omit [NeZero q] in
theorem identity {α : Type*} (C : Finset Char) (s : Finset α) (v : α → ℕ) (w : α → ℝ) :
    ∑ χ∈C,‖∑ n∈s,(w n:ℂ)*χ (v n:ZMod q)‖^2=
      ∑ n∈s,∑ m∈s,(w n*w m)*(corr C (v n) (v m)).re := by
  classical
  let P (χ : Char) := ∑ n∈s,(w n:ℂ)*χ (v n:ZMod q)
  have hp (χ : Char) : P χ*conj (P χ)=
      ∑ i∈s,∑ j∈s,(w i*w j:ℂ)*(χ (v i:ZMod q)*conj (χ (v j:ZMod q))) := by
    simp only [P,map_sum,map_mul,conj_ofReal,sum_mul,mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  have he : (∑ χ∈C,P χ*conj (P χ))=
      ∑ i∈s,∑ j∈s,(w i*w j:ℂ)*corr C (v i) (v j) := by
    simp_rw [hp];rw [sum_comm]
    apply sum_congr rfl;intro i _
    rw [sum_comm]
    simp [corr,mul_sum]
  have h := congrArg Complex.re he
  simpa only [P,mul_conj,re_sum,←Complex.sq_norm,ofReal_re,←ofReal_mul,Complex.re_ofReal_mul] using h

theorem full (a b : ℕ) :
    (corr (univ : Finset Char) a b).re ≤ if a%q=b%q then (q.totient:ℝ) else 0 := by
  classical
  by_cases ha : IsUnit (a:ZMod q)
  · by_cases hb : IsUnit (b:ZMod q)
    · obtain ⟨u,hu⟩ := ha
      obtain ⟨v,hv⟩ := hb
      have h := ThetaVarianceExhaustion.kernel v u
      change (∑ χ : Char,χ (u:ZMod q)*conj (χ (v:ZMod q)))=_ at h
      have full_eq : corr (univ : Finset Char) a b=if u=v then (q.totient:ℂ) else 0 := by
        simpa only [corr,hu,hv] using h
      have eqv : u=v ↔ a%q=b%q := by
        constructor
        · intro he
          have e : (a:ZMod q)=(b:ZMod q) := hu.symm.trans ((congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) he).trans hv)
          simpa only [ZMod.val_natCast] using congrArg ZMod.val e
        · intro hval;apply Units.ext;rw [hu,hv]
          apply ZMod.val_injective q;simpa only [ZMod.val_natCast] using hval
      rw [full_eq]
      by_cases he : u=v
      · rw [if_pos he,if_pos (eqv.mp he)];simp
      · rw [if_neg he,if_neg (he ∘ eqv.mpr)];simp
    · simp only [corr,MulChar.map_nonunit _ hb,map_zero,mul_zero,sum_const_zero,zero_re]
      split_ifs <;> positivity
  · simp only [corr,MulChar.map_nonunit _ ha,zero_mul,sum_const_zero,zero_re]
    split_ifs <;> positivity

#print axioms identity
#print axioms full
end
end Arxiv.«2501.03234».ThetaCharacterPolynomialEnergy
