import HosoyaCompositeFactorSpectrum

/-! The signed Frobenius period turns extension-field membership into a roots-of-unity test. -/
namespace Arxiv.«2211.10788».IndexFactorCensus
open Polynomial
open scoped Polynomial
noncomputable section

def extensionTorusOrder (p n : ℕ) : ℕ :=
  if (p%5=2 ∨ p%5=3) ∧ Odd n then p^n+1 else p^n-1

theorem extension_order_pos {p n : ℕ} (pp : p.Prime) (hn : 0<n) : 0<extensionTorusOrder p n := by
  have h := one_lt_pow₀ pp.one_lt hn.ne'
  unfold extensionTorusOrder
  split <;> omega

theorem extension_order_coprime {p n : ℕ} (pp : p.Prime) (hn : 0<n) : ¬p∣extensionTorusOrder p n := by
  have h := one_lt_pow₀ pp.one_lt hn.ne'
  have div : p∣p^n := dvd_pow_self _ hn.ne'
  have no : ¬p∣1 := pp.not_dvd_one
  unfold extensionTorusOrder
  split
  · intro dv
    exact no ((Nat.dvd_add_iff_right div).mpr dv)
  · intro dv
    exact no ((Nat.dvd_add_iff_right dv).mpr (show p∣p^n-1+1 by rwa [Nat.sub_add_cancel (by omega : 1≤p^n)]))

theorem signed_order_test (p t n : ℕ) (pp : p.Prime) :
    orderOf (if p%5=2 ∨ p%5=3 then -(p:ZMod t) else (p:ZMod t))∣n ↔
      t∣extensionTorusOrder p n := by
  have hn : 1≤p^n := Nat.one_le_pow _ _ pp.pos
  have plus : -(p:ZMod t)^n=1 ↔ t∣p^n+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    constructor <;> intro h <;> linear_combination -h
  have minus : (p:ZMod t)^n=1 ↔ t∣p^n-1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sub hn,Nat.cast_pow,Nat.cast_one,sub_eq_zero]
  rw [orderOf_dvd_iff_pow_eq_one]
  by_cases sw : p%5=2 ∨ p%5=3
  · by_cases ho : Odd n
    · simpa [sw,ho,extensionTorusOrder,ho.neg_pow] using plus
    · have he : Even n := Nat.not_odd_iff_even.mp ho
      simpa [sw,ho,extensionTorusOrder,he.neg_pow] using minus
  · simpa [sw,extensionTorusOrder] using minus

theorem affine_extension_test {p r d : ℕ} [Fact p.Prime]
    (hp5 : p≠5) {a b x : AlgebraicClosure (ZMod p)} (ha : a^2=a+1) (hb : b^2=b+1)
    (hba : b=1-a) (hab : a≠b) (hA : (3+a)*a^r≠0) (hB : (3+b)*b^r≠0)
    (hd : 0<d) (hx : ((upperIndexPolynomial r d).map (Int.castRingHom (ZMod p))).aeval x=0) (n : ℕ) :
    x^(p^n)=x ↔ ((x+a)/(x+b))^(extensionTorusOrder p n)=1 := by
  let g := minpoly (ZMod p) x
  have hg : Irreducible g := minpoly.irreducible (Algebra.IsIntegral.isIntegral x)
  have hz : g.aeval x=0 := minpoly.aeval _ _
  have hdv := (hg.dvd_iff_aeval_eq_zero hz).mp hx
  have fixed : g.natDegree∣n ↔ x^(p^n)=x := by
    rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,←hg.dvd_iff_aeval_eq_zero hz]
    simp [Nat.card_eq_fintype_card,sub_eq_zero]
  rw [←fixed,upperIndexPolynomial_affine_factor_degree hp5 ha hb hba hab hA hB hd hg hz hdv,
    ←orderOf_dvd_iff_pow_eq_one]
  exact signed_order_test p _ n Fact.out

#print axioms extension_order_pos
#print axioms extension_order_coprime
#print axioms signed_order_test
#print axioms affine_extension_test
end
end Arxiv.«2211.10788».IndexFactorCensus
