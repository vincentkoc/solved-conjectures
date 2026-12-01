import CunninghamJonesTameCyclotomicNorms

/-! The odd radical of two retains its full degree over the odd
cyclotomic field: the value group precludes a prime root of two. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField
open scoped Classical
noncomputable section

theorem relative_radical_irreducible {e : ℕ} (odd : Odd e) {z : Dyadic}
    (prim : IsPrimitiveRoot z e) : Irreducible (X^e-C 2 : (ℚ_[2]⟮z⟯)[X]) := by
  apply X_pow_sub_C_irreducible_of_odd odd
  intro p pr _ b power
  have bn : b≠0 := by
    intro eq
    rw [eq,zero_pow pr.ne_zero] at power
    exact (by norm_num : (0:ℚ_[2]⟮z⟯)≠2) power
  obtain ⟨c,cn,norm⟩ := scalar_norm odd prim b bn
  have val : ‖c^p‖=‖(2:ℚ_[2])‖ := by
    rw [norm_pow,←norm,←norm_pow]
    have eq : (b:Dyadic)^p=2 := congrArg (fun x : ℚ_[2]⟮z⟯ => (x:Dyadic)) power
    rw [eq]
    simpa using (int_norm 2)
  rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero _ cn),
    Padic.norm_eq_zpow_neg_valuation (by norm_num : (2:ℚ_[2])≠0),
    zpow_right_inj₀ (by norm_num) (by norm_num),neg_inj,Padic.valuation_pow,show (2:ℚ_[2]).valuation=1 from Padic.valuation_p] at val
  have dv : (p:ℤ)∣1 := ⟨_,val.symm⟩
  exact pr.not_dvd_one (by exact_mod_cast dv)

theorem relative_radical_minpoly {e : ℕ} (odd : Odd e) {z u : Dyadic}
    (prim : IsPrimitiveRoot z e) (root : u^e=2) :
    minpoly ℚ_[2]⟮z⟯ u=(X^e-C 2 : (ℚ_[2]⟮z⟯)[X]) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic (relative_radical_irreducible odd prim)
    _ (monic_X_pow_sub_C _ odd.pos.ne')
  simp [root,map_ofNat]

#print axioms relative_radical_irreducible
#print axioms relative_radical_minpoly
end
end CunninghamChain.JonesFactorCounting.TameFields
