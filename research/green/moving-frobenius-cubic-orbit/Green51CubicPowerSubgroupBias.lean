import Green51PowerTraceSecondMoment
import Green51PowerMomentBudget

/-! # a square-root bound for complete power traces on nonzero field elements -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalPowers
open scoped Classical BigOperators

namespace Green51FrobeniusCubicOrbit

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem unit_fibres {j : ℕ} (pos : 0 < j) (c : K) (nz : c≠0) (b : K) :
    (univ.filter (fun x : Kˣ => c*(x:K)^j=b)).card ≤ j.gcd (Fintype.card K-1) := by
  classical
  apply le_trans _ (gcd_fibres nz pos b)
  apply card_le_card_of_injOn (fun x : Kˣ => (x:K))
  · intro x h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  · intro x _ y _ eq
    exact Units.ext eq

theorem invariant (j : ℕ) (c : K) (a : Kˣ) :
    transform (fun x : Kˣ => (x:K)^j) (c*(a:K)^j)=transform (fun x : Kˣ => (x:K)^j) c := by
  unfold transform
  rw [←Equiv.sum_comp (Equiv.mulLeft a) (fun x : Kˣ => additive ((x:K)^j*c))]
  apply sum_congr rfl
  intro x _
  change additive ((x:K)^j*(c*(a:K)^j))=additive (((a:K)*(x:K))^j*c)
  rw [mul_pow];congr 1;ring

theorem bias_sq {j : ℕ} (pos : 0 < j) (c : K) (nz : c≠0) :
    transform (fun x : Kˣ => (x:K)^j) c^2 ≤ (j.gcd (Fintype.card K-1):ℤ)^2*Fintype.card K := by
  classical
  let f := fun x : Kˣ => (x:K)^j
  let d := j.gcd (Fintype.card K-1)
  let W := fun b : K => transform f b^2
  have cap (b : K) : (univ.filter (fun x : Kˣ => f x=b)).card ≤ d := by
    simpa only [one_mul] using unit_fibres pos (1:K) one_ne_zero b
  have orbit := bounded_pullback (fun a : Kˣ => c*(a:K)^j) W (fun b => sq_nonneg _) d (unit_fibres pos c nz)
  have const (a : Kˣ) : W (c*(a:K)^j)=W c := congrArg (·^2) (invariant j c a)
  simp_rw [const] at orbit
  rw [sum_const,card_univ,nsmul_eq_mul] at orbit
  have total := energy_cap f d cap
  have bound := orbit.trans (mul_le_mul_of_nonneg_left total (by positivity : (0:ℤ) ≤ d))
  have card : (0:ℤ)<Fintype.card Kˣ := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Kˣ)
  change (W c) ≤ (d:ℤ)^2*Fintype.card K
  apply le_of_mul_le_mul_left (a := (Fintype.card Kˣ : ℤ)) _ card
  calc _ ≤ _ := bound
       _ = _ := by ring

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.unit_fibres
#print axioms Green51FrobeniusCubicOrbit.invariant
#print axioms Green51FrobeniusCubicOrbit.bias_sq
