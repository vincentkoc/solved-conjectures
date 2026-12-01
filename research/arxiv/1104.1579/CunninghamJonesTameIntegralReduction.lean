import CunninghamJonesTameRadicalApproximation
import CunninghamJonesLocalPrimaryReduction

/-! A root of a monomial residue block at the Eisenstein radius
approximates a root of the corresponding odd binomial. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial Finset
open scoped Classical
noncomputable section

def evalAt (z : Dyadic) : DyadicPolynomial →+* Dyadic := eval₂RingHom closureMap z

@[simp] theorem evalAt_X (z : Dyadic) : evalAt z X=z := eval₂_X ..
@[simp] theorem evalAt_C (z : Dyadic) (c : ℤ_[2]) : evalAt z (C c)=closureMap c := eval₂_C ..

theorem eval_bound {z : Dyadic} (small : ‖z‖≤1) (F : DyadicPolynomial) : ‖evalAt z F‖≤1 := by
  induction F using Polynomial.induction_on' with
  | add A B a b =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)
  | monomial n c =>
    change ‖eval₂ closureMap z (monomial n c)‖≤1
    rw [eval₂_monomial,norm_mul,norm_closureMap,norm_pow]
    exact mul_le_one₀ (PadicInt.norm_le_one _) (by positivity) (pow_le_one₀ (norm_nonneg _) small)

theorem reduce_zero {F : DyadicPolynomial} (zero : F.map PadicInt.toZMod=0) :
    C (2:ℤ_[2])∣F := by
  apply (C_dvd_iff_dvd_coeff ..).mpr
  intro i
  have eq := congrArg (fun P : Binary => P.coeff i) zero
  simp only [coeff_map,coeff_zero] at eq
  have h := (RingHom.mem_ker (f:=PadicInt.toZMod)).mpr eq
  rwa [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h

theorem eval_near_constant {z : Dyadic} (small : ‖z‖<1) (D : DyadicPolynomial) :
    ‖evalAt z D-closureMap (D.coeff 0)‖<1 := by
  have eq := congrArg (evalAt z) (divX_mul_X_add D)
  simp only [map_add,map_mul] at eq
  simp only [evalAt_X,evalAt_C] at eq
  rw [←eq,add_sub_cancel_right,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (eval_bound small.le _)).trans_lt small

theorem unit_plus_one {c : ℤ_[2]} (unit : ‖c‖=1) : ‖c+1‖<1 := by
  have nc : PadicInt.toZMod c ≠ 0 := by
    intro zero
    have h := (RingHom.mem_ker (f:=PadicInt.toZMod)).mpr zero
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
    exact (ne_of_lt ((PadicInt.norm_lt_one_iff_dvd _).mpr h)) unit
  have eq : PadicInt.toZMod (c+1)=0 := by
    rw [map_add,map_one]
    generalize PadicInt.toZMod c = v at nc ⊢
    fin_cases v <;> first | contradiction | decide
  have h := (RingHom.mem_ker (f:=PadicInt.toZMod)).mpr eq
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
  exact (PadicInt.norm_lt_one_iff_dvd _).mpr h

theorem monomial_approx {F : DyadicPolynomial} {e : ℕ} {z : Dyadic}
    (modTwo : F.map PadicInt.toZMod=X^e) (hz : evalAt z F=0)
    (small : ‖z‖<1) (size : ‖z‖^e=‖(2:Dyadic)‖) : ‖z^e-2‖<‖(2:Dyadic)‖ := by
  obtain ⟨D,eq⟩ := reduce_zero (F:=F-X^e) (by simp [modTwo])
  have a := congrArg (evalAt z) eq
  simp only [map_sub,map_pow,map_mul,hz,zero_sub] at a
  simp only [evalAt_X,map_ofNat] at a
  have np : 0<‖(2:Dyadic)‖ := norm_pos_iff.mpr (by norm_num)
  have q := congrArg norm a
  rw [norm_neg,norm_pow,size,norm_mul] at q
  have one : ‖evalAt z D‖=1 := by nlinarith
  have nr := eval_near_constant small D
  have q0 : ‖D.coeff 0‖=1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra! bad
    have h := (IsUltrametricDist.norm_add_le_max (evalAt z D-closureMap (D.coeff 0)) (closureMap (D.coeff 0))).trans_lt
      (max_lt nr (by rwa [norm_closureMap]))
    simp [one] at h
  have h := (IsUltrametricDist.norm_add_le_max (evalAt z D-closureMap (D.coeff 0)) (closureMap (D.coeff 0+1))).trans_lt
    (max_lt nr (by rw [norm_closureMap];exact unit_plus_one q0))
  rw [map_add,map_one] at h
  have u : ‖evalAt z D+1‖<1 := by simpa only [←add_assoc,sub_add_cancel] using h
  rw [show z^e-2= -(2*(evalAt z D+1)) by linear_combination -a,norm_neg,norm_mul]
  simpa using mul_lt_mul_of_pos_left u np

#print axioms monomial_approx
end
end CunninghamChain.JonesFactorCounting.TameFields
