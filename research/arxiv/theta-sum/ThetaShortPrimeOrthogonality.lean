import ThetaShortPrimitiveKernel
import ThetaIndividualPrimitiveFourth

/-! Exact primitive odd orthogonality for positive labels below the first congruence collision. -/
namespace Arxiv.«2501.03234».ThetaShortPrimeOrthogonality
open Finset Complex DirichletCharacter ThetaOddCharacterMean ThetaPrimitiveMomentLower
open ThetaCharacterPolynomialEnergy
open scoped ComplexConjugate
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem odd_primitive (χ : DirichletCharacter ℂ p) (h : χ.Odd) : χ.IsPrimitive := by
  exact ((Nat.dvd_prime Fact.out).mp χ.conductor_dvd_level).resolve_left
    (fun hc => ne_one h (χ.eq_one_iff_conductor_eq_one.mpr hc))

theorem chars_eq : good p=oddChars p := by
  ext χ
  rw [mem_good,mem_odd]
  exact ⟨And.left,fun h => ⟨h,odd_primitive χ h⟩⟩

private theorem unit_kernel (v u : (ZMod p)ˣ) :
    2*(∑ χ∈good p,χ (u:ZMod p)*conj (χ (v:ZMod p))) =
      (if u=v then (p.totient:ℂ) else 0)-(if -u=v then (p.totient:ℂ) else 0) := by
  classical
  rw [chars_eq,oddChars,sum_filter,mul_sum]
  have he (χ : DirichletCharacter ℂ p) :
      2*(if χ.Odd then χ (u:ZMod p)*conj (χ (v:ZMod p)) else 0)=
        χ (u:ZMod p)*conj (χ (v:ZMod p))-χ ((-u:(ZMod p)ˣ):ZMod p)*conj (χ (v:ZMod p)) := by
    rcases χ.even_or_odd with h|h
    · rw [if_neg h.not_odd,Units.val_neg,h.eval_neg];ring
    · rw [if_pos h,Units.val_neg,h.eval_neg];ring
  simp only [he,sum_sub_distrib,ThetaVarianceExhaustion.kernel]

theorem small {a b : ℕ} (ha : 0<a) (hb : 0<b) (hs : a+b<p) :
    2*corr (good p) a b=if a=b then (p.totient:ℂ) else 0 := by
  let u : (ZMod p)ˣ := Units.mk0 (a:ZMod p) (by
    intro he;have h := congrArg ZMod.val he;simp [ZMod.val_natCast_of_lt (by omega : a<p)] at h;omega)
  let v : (ZMod p)ˣ := Units.mk0 (b:ZMod p) (by
    intro he;have h := congrArg ZMod.val he;simp [ZMod.val_natCast_of_lt (by omega : b<p)] at h;omega)
  have he : u=v ↔ a=b := by
    constructor
    · intro h
      have e : (a:ZMod p)=(b:ZMod p) := congrArg Units.val h
      simpa only [ZMod.val_natCast_of_lt (by omega : a<p),ZMod.val_natCast_of_lt (by omega : b<p)] using congrArg ZMod.val e
    · rintro rfl;rfl
  have hn : -u≠v := by
    intro h
    have e : -(a:ZMod p)=(b:ZMod p) := congrArg Units.val h
    have e' : ((a+b:ℕ):ZMod p)=0 := by push_cast;rw [←e,add_neg_cancel]
    have hh := congrArg ZMod.val e'
    simp only [ZMod.val_natCast_of_lt hs,ZMod.val_zero] at hh
    omega
  simpa only [corr,if_neg hn,sub_zero,he,u,v,Units.val_mk0] using unit_kernel v u

theorem count (hp : 2<p) : 2*((good p).card:ℝ)=p.totient := by
  have h := small (p:=p) (a:=1) (b:=1) (by decide) (by decide) (by omega)
  simp [corr] at h
  exact_mod_cast h

#print axioms small
#print axioms count
end
end Arxiv.«2501.03234».ThetaShortPrimeOrthogonality
