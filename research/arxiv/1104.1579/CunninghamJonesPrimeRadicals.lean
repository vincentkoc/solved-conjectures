import Erdos478GapPatternMeans
import Mathlib.FieldTheory.AbelRuffini

/-! Splitting fields and local order obstructions for prime radical polynomials. -/

namespace CunninghamChain.JonesSmoothOrders
open Polynomial Erdos478.SplittingDensity
open scoped Classical
noncomputable section

def radical (a l : ℕ) : ℤ[X] := X^l - C (a : ℤ)

theorem prime_radical_irreducible {a l : ℕ} (ha : a.Prime) (hl : l.Prime) :
    Irreducible ((radical a l).map (Int.castRingHom ℚ)) := by
  have he : (radical a l).map (Int.castRingHom ℚ)=X^l-C (a:ℚ) := by simp [radical]
  rw [he]
  apply X_pow_sub_C_irreducible_of_prime hl
  intro b h
  have hn := congrArg (fun z : ℚ => z.num.natAbs) h
  have he : b.num.natAbs^l=a := by simpa [Rat.num_pow, Int.natAbs_pow] using hn
  exact (Nat.Prime.not_prime_pow (x:=b.num.natAbs) hl.two_le) (he.symm ▸ ha)

/-- The radical field contains a degree-l subfield and the degree-(l−1)
cyclotomic subfield. Their coprime degrees both divide the total degree. -/
theorem radical_field_degree {a l : ℕ} (ha : a.Prime) (hl : l.Prime) :
    l*(l-1) ∣ Module.finrank ℚ (SplitField (radical a l)) := by
  let F := (radical a l).map (Int.castRingHom ℚ)
  let K := SplitField (radical a l)
  let i := algebraMap ℚ K
  have hf : (F.map i).Splits := SplittingField.splits F
  have he : F=X^l-C (a:ℚ) := by simp [F,radical]
  have dl : l ∣ Module.finrank ℚ K := by
    have h := (prime_radical_irreducible ha hl).natDegree_dvd_finrank hf
    change F.natDegree ∣ _ at h
    rwa [he,natDegree_X_pow_sub_C] at h
  have hr : ((X^l-1 : ℚ[X]).map i).Splits :=
    splits_X_pow_sub_one_of_X_pow_sub_C i l (by exact_mod_cast ha.ne_zero)
      (he ▸ hf)
  have hc : ((cyclotomic l ℚ).map i).Splits := hr.of_dvd
    (by simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one, C_1] using
      (monic_X_pow_sub_C (1:K) hl.ne_zero).ne_zero)
    (Polynomial.map_dvd i (cyclotomic.dvd_X_pow_sub_one l ℚ))
  have dl' := (cyclotomic.irreducible_rat hl.pos).natDegree_dvd_finrank hc
  rw [natDegree_cyclotomic,Nat.totient_prime hl] at dl'
  exact (hl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by have := hl.two_le; omega)
    (by have := hl.two_le; omega))).mul_dvd_of_dvd_of_dvd dl dl'

/-- When a prime factor l of q−1 fails to divide the order of a, the
radical polynomial splits completely modulo q. -/
theorem radical_splits_of_order {a l q : ℕ} (hq : q.Prime) (hl : l.Prime)
    (hd : l ∣ q-1) (horder : ¬ l ∣ orderOf (a : ZMod q)) :
    ((radical a l).map (Int.castRingHom (ZMod q))).Splits := by
  let : Fact q.Prime := ⟨hq⟩
  by_cases hz : (a : ZMod q)=0
  · have eq : (radical a l).map (Int.castRingHom (ZMod q))=X^l-C (a : ZMod q) := by simp [radical]
    rw [eq,hz,C_0,sub_zero]
    exact Splits.X.pow l
  have ha' : (a : ZMod q)≠0 := hz
  obtain ⟨t,ht⟩ := hd
  have ho := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha')
  rw [ht] at ho
  have hpow := orderOf_dvd_iff_pow_eq_one.mp
    ((hl.coprime_iff_not_dvd.mpr horder).symm.dvd_mul_left.mp ho)
  have hdiv : X^l-C (a:ZMod q) ∣ (X^(q-1)-1 : (ZMod q)[X]) := by
    simpa only [ht,pow_mul,← C_pow,hpow,C_1] using
      sub_dvd_pow_sub_pow (X^l : (ZMod q)[X]) (C (a:ZMod q)) t
  have eq : ((X : (ZMod q)[X])^(q-1)-1)*X=X^q-X := by
    rw [sub_mul,one_mul,← pow_succ,Nat.sub_add_cancel (by have := hq.one_lt; omega)]
  have hs := GaloisField.splits_zmod_X_pow_sub_X q
  rw [← eq] at hs
  have nz : (X^(q-1)-1 : (ZMod q)[X]) ≠ 0 :=
    (monic_X_pow_sub_C (1:ZMod q) (by have := hq.one_lt; omega : q-1≠0)).ne_zero
  simpa [radical] using hs.of_dvd (mul_ne_zero nz X_ne_zero) (hdiv.trans (dvd_mul_right ..))

#print axioms prime_radical_irreducible
#print axioms radical_field_degree
#print axioms radical_splits_of_order

end
end CunninghamChain.JonesSmoothOrders
