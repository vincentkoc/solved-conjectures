import HosoyaJointPrimeResidues
import HosoyaPrimeAtomScale

/-! Any fixed finite number of translated unit restrictions has a sieve main term
that eventually dominates the common-prime tail. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Topology Real IndexDivisors PrimeGcdAtoms ShiftedGcdLaw ShiftedPrimeTails
noncomputable section

theorem scaled_joint_tail (A W E : ℕ) :
    Tendsto (fun K : ℕ => (W:ℝ)*rankTail K*A*(sieveScale K)^E) atTop (𝓝 0) := by
  have top := tendsto_natCast_atTop_atTop (R:=ℝ)
  have p (j : ℕ) : Tendsto (fun K : ℕ => log (K:ℝ)^j/(K:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp top
  let C := (W:ℝ)*(2*exp 4)*40*A*(4*exp 4)^E
  have l := (((p E).const_mul 2).add (p (E+1))).const_mul C
  simp only [mul_zero,add_zero] at l
  apply l.congr
  intro K
  dsimp [C,rankTail,sieveScale]
  rw [Real.log_pow,pow_succ]
  push_cast
  rw [show 2*exp 4*(2*log (K:ℝ))=4*exp 4*log (K:ℝ) by ring,mul_pow]
  ring

theorem classes_density_lower :
    ∀ᶠ K : ℕ in atTop,∀ (F : Finset Test) {A a : ℕ},0<A → a<A →
      (∀ q : ℕ,q.Prime → q≤(shifts F).card → q∣A) →
      (1/(sieveScale K)^((shifts F).card^2))/(A:ℝ) ≤
        ((classes F A a (K^2)).card:ℝ)/(A*roughProduct A (K^2)).totient := by
  have top : Tendsto (fun K : ℕ => K^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [top.eventually rough_allowed_lower] with K lower
  intro F A a ap lt covered
  let P := roughProduct A (K^2)
  have ar : 0<(A:ℝ) := by exact_mod_cast ap
  have mp : 0<(A*P).totient := Nat.totient_pos.mpr (Nat.mul_pos ap (roughProduct_pos ..))
  have low := lower (shifts F) A (insert_nonempty ..) covered
  rw [classes_card F lt]
  calc
    _ ≤ (((allowed (shifts F) P).card:ℝ)/P)/A := div_le_div_of_nonneg_right
      (by simpa only [sieveScale,Nat.cast_pow,div_pow,one_pow] using low) ar.le
    _ = ((allowed (shifts F) P).card:ℝ)/(A*P:ℕ) := by push_cast;ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast mp) (by exact_mod_cast Nat.totient_le (A*P))

#print axioms scaled_joint_tail
#print axioms classes_density_lower
end
end Arxiv.«2211.10788».JointPrimeGcd
