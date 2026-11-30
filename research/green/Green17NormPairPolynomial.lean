import Green17FiniteFieldNormForms

/-! # Two ternary norm forms of consecutive degrees -/

namespace Green17NormPairPolynomial

open MvPolynomial Module Finset

variable {ι : Type*}

noncomputable def basis (j : ℕ) (hj : j ≠ 0) : Basis (Fin j) (ZMod 3) (GaloisField 3 j) :=
  Module.finBasisOfFinrankEq (ZMod 3) _ (GaloisField.finrank 3 hj)

noncomputable def mix (k : ℕ) (hk : k ≠ 0) (L : Fin (k+1) → MvPolynomial ι (ZMod 3))
    (M : Fin k → MvPolynomial ι (ZMod 3)) :=
  Green17FiniteFieldNormForms.form (basis (k+1) (by omega)) L +
    Green17FiniteFieldNormForms.form (basis k hk) M

theorem degree_bound {k : ℕ} (hk : k ≠ 0) (L : Fin (k+1) → MvPolynomial ι (ZMod 3))
    (M : Fin k → MvPolynomial ι (ZMod 3)) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hM : ∀ i, (M i).totalDegree ≤ 1) : (mix k hk L M).totalDegree ≤ k+1 :=
  (totalDegree_add ..).trans (max_le (Green17FiniteFieldNormForms.degree_bound _ _ hL)
    ((Green17FiniteFieldNormForms.degree_bound _ _ hM).trans (Nat.le_succ k)))

theorem simultaneous {k : ℕ} (hk : k ≠ 0) (L : Fin (k+1) → MvPolynomial ι (ZMod 3))
    (M : Fin k → MvPolynomial ι (ZMod 3)) (v : ι → ZMod 3)
    (hL : ∀ i, eval (-v) (L i) = -eval v (L i)) (hM : ∀ i, eval (-v) (M i) = -eval v (M i)) :
    eval v (mix k hk L M)=0 ∧ eval (-v) (mix k hk L M)=0 ↔
      (∀ i, eval v (L i)=0) ∧ (∀ i, eval v (M i)=0) := by
  let b := basis (k+1) (by omega)
  let c := basis k hk
  let f := Green17FiniteFieldNormForms.form b L
  let g := Green17FiniteFieldNormForms.form c M
  change eval v (f+g)=0 ∧ eval (-v) (f+g)=0 ↔ _
  rw [map_add,map_add,Green17FiniteFieldNormForms.negate b L v hL,Green17FiniteFieldNormForms.negate c M v hM,
    ←Green17FiniteFieldNormForms.zero_iff b L v,←Green17FiniteFieldNormForms.zero_iff c M v]
  let a := eval v f
  let z := eval v g
  change (a+z=0 ∧ (-1:ZMod 3)^(k+1)*a+(-1)^k*z=0) ↔ a=0 ∧ z=0
  constructor
  · rintro ⟨h1,h2⟩
    have h3 : (-1:ZMod 3)^k*(z-a)=0 := calc
      _ = (-1:ZMod 3)^(k+1)*a+(-1)^k*z := by ring
      _ = _ := h2
    have eq := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero k (by decide))
    have ternary : ∀ x y : ZMod 3, x+y=0 → y-x=0 → x=0 ∧ y=0 := by decide
    exact ternary a z h1 eq
  · rintro ⟨ha,hz⟩
    simp [ha,hz]

end Green17NormPairPolynomial

#print axioms Green17NormPairPolynomial.basis
#print axioms Green17NormPairPolynomial.mix
#print axioms Green17NormPairPolynomial.degree_bound
#print axioms Green17NormPairPolynomial.simultaneous
