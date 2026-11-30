import CunninghamJonesWildResidueSeparation
import CunninghamJonesWildBinaryLayers
import CunninghamJonesWildFactorFibers

/-! The odd part of the degree bounds the number of dyadic factors uniformly in its two-part. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical Polynomial
noncomputable section

theorem dyadic_residue_support {d h : ℕ} (odd : Odd d) {g : Binary}
    (irr : Irreducible g) (mon : g.Monic) (div : g∣X*(X^(2^h*d)-1)) :
    g∈insert X (normalizedFactors (X^d-1:Binary)).toFinset := by
  rw [odd_part_binary] at div
  rcases irr.prime.dvd_or_dvd div with x | y
  · exact mem_insert.mpr (Or.inl (eq_of_monic_of_associated mon monic_X (irr.associated_of_dvd irreducible_X x)))
  · have nz : (X^d-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero odd.pos (1:ZMod 2)
    exact mem_insert_of_mem (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_normalizedFactors_iff nz).mpr ⟨irr,mon,irr.prime.dvd_of_dvd_pow y⟩))

theorem at_most_one_away_from_one {n : ℕ} (pos : 0<2*n) {g : Binary}
    (irr : Irreducible g) (mon : g.Monic) (away : g≠X-1)
    {A B : DyadicPolynomial} (ha : g∣A.map PadicInt.toZMod)
    (hb : g∣B.map PadicInt.toZMod) (div : A*B∣integralModel (2*n)) : False := by
  have mapped := Polynomial.map_dvd PadicInt.toZMod div
  rw [Polynomial.map_mul] at mapped
  have both := (mul_dvd_mul ha hb).trans mapped
  rw [binary_model] at both
  have one := (dvd_mul_right g g).trans both
  rcases irr.prime.dvd_or_dvd one with x | y
  · have eq := eq_of_monic_of_associated mon monic_X (irr.associated_of_dvd irreducible_X x)
    exact no_binary_double_zero pos (eq ▸ both)
  · have sq : (X^(2*n)-1:Binary)=(X^n-1)^2 := by simpa using odd_part_binary n 1
    rw [sq] at y
    have root := shared_wild_residue irr.ne_zero ha hb div (irr.prime.dvd_of_dvd_pow y)
    have linear : Irreducible (X-1:Binary) := by simpa using irreducible_X_sub_C (1:ZMod 2)
    exact away (eq_of_monic_of_associated mon (by simpa using monic_X_sub_C (1:ZMod 2))
      (irr.associated_of_dvd linear root))

theorem at_most_two_at_one {d k : ℕ} (odd : Odd d) {A B C : DyadicPolynomial}
    (ha : X-1∣A.map PadicInt.toZMod) (hb : X-1∣B.map PadicInt.toZMod)
    (hc : X-1∣C.map PadicInt.toZMod) (div : A*B*C∣integralModel (2^(k+1)*d)) : False := by
  cases k with
  | zero =>
    have all := Polynomial.map_dvd PadicInt.toZMod div
    rw [Polynomial.map_mul,Polynomial.map_mul,binary_model] at all
    have three := (mul_dvd_mul (mul_dvd_mul ha hb) hc).trans all
    exact no_binary_triple_one odd (by simpa [pow_succ] using three)
  | succ k =>
    apply no_three_at_one (j:=2^(k+1+1)*d) _ ha hb hc div
    refine ⟨2^k*d,?_⟩
    rw [pow_succ,pow_succ]
    ring

theorem odd_part_factor_bound {d : ℕ} (odd : Odd d) (h : ℕ) :
    (localFactors (2^h*d)).card≤2+binaryCount (X^d-1) := by
  have nz : (X^d-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero odd.pos (1:ZMod 2)
  cases h with
  | zero =>
    simp only [pow_zero,one_mul]
    have b := binary_factor_bound odd.pos
    rw [binaryCount_mul X_ne_zero nz,show binaryCount X=1 by
      simp [binaryCount,normalizedFactors_irreducible irreducible_X]] at b
    omega
  | succ k =>
    let j := 2^(k+1)*d
    have pos : 0<j := Nat.mul_pos (by positivity) odd.pos
    have eq : j=2*(2^k*d) := by dsimp [j];rw [pow_succ];ring
    let f (a : ↥(localFactors j)) := (binary_residue_exists pos a).choose
    have spec (a) : Irreducible (f a) ∧ (f a).Monic ∧ f a∣binaryReduction pos a :=
      (binary_residue_exists pos a).choose_spec
    let S := insert (X:Binary) (normalizedFactors (X^d-1:Binary)).toFinset
    have cover (a) : f a∈S := by
      have sub := Polynomial.map_dvd PadicInt.toZMod (local_subproduct pos {a})
      simp only [prod_singleton,binary_model] at sub
      exact dyadic_residue_support odd (spec a).1 (spec a).2.1 ((spec a).2.2.trans sub)
    have cmp := one_double_fiber f S (X-1) cover (by
      intro a b same away
      by_contra ne
      have sub := two_factor_subproduct pos ne
      rw [congrArg integralModel eq] at sub
      exact at_most_one_away_from_one (eq ▸ pos) (spec a).1 (spec a).2.1 away
        (spec a).2.2 (same ▸ (spec b).2.2) sub) (by
      intro a b c ha hb hc ab ac bc
      exact at_most_two_at_one odd (ha ▸ (spec a).2.2) (hb ▸ (spec b).2.2)
        (hc ▸ (spec c).2.2) (three_factor_subproduct pos ab ac bc))
    rw [Fintype.card_coe] at cmp
    have cap := (normalizedFactors (X^d-1:Binary)).toFinset_card_le
    have ins := card_insert_le (X:Binary) (normalizedFactors (X^d-1:Binary)).toFinset
    change (localFactors j).card≤2+(normalizedFactors (X^d-1:Binary)).card
    dsimp [S] at cmp
    omega

#print axioms odd_part_factor_bound
end
end CunninghamChain.JonesFactorCounting
