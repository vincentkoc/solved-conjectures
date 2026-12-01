import Mathlib

/-! Polynomial part of the square root at infinity, obtained by cancelling successive leading terms. -/
namespace CunninghamChain.JonesQuadraticShifts
open Polynomial
noncomputable section
namespace OverField
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem degree_drops {p q : K[X]} (pos : 0<p.natDegree) (eq : p.natDegree=q.natDegree)
    (lc : p.leadingCoeff=q.leadingCoeff) : (p-q).natDegree<p.natDegree := by
  have pn : p ≠ 0 := by intro h;simp [h] at pos
  have qn : q ≠ 0 := by intro h;simp [h] at eq;omega
  by_cases z : p-q=0
  · simpa [z] using pos
  exact (natDegree_lt_iff_degree_lt z).mpr (by
    rw [←degree_eq_natDegree pn]
    exact degree_sub_lt_left (by rw [degree_eq_natDegree pn,degree_eq_natDegree qn,eq]) pn lc)

theorem improve_approximation (p q : K[X]) {m : ℕ} (mp : 0 < m) (deg : q.natDegree=m)
    (low : m ≤ (p-q^2).natDegree) (high : (p-q^2).natDegree<2*m) :
    ∃ u : K[X], u.natDegree=m ∧ u.leadingCoeff=q.leadingCoeff ∧
      (p-u^2).natDegree<(p-q^2).natDegree := by
  let r := p-q^2
  let b := r.leadingCoeff/(2*q.leadingCoeff)
  let h := C b*X^(r.natDegree-m)
  have qn : q≠0 := by intro z;simp [z] at deg;omega
  have rn : r≠0 := by intro z;change m≤r.natDegree at low;simp [z] at low;omega
  have lc := leadingCoeff_ne_zero.mpr qn
  have bn : b≠0 := div_ne_zero (leadingCoeff_ne_zero.mpr rn) (mul_ne_zero (by norm_num) lc)
  have dh : h.natDegree=r.natDegree-m := natDegree_C_mul_X_pow _ _ bn
  have lh : h.leadingCoeff=b := by simp [h]
  have hn : h≠0 := leadingCoeff_ne_zero.mp (lh ▸ bn)
  have small : h.natDegree<q.natDegree := by rw [dh,deg];change r.natDegree<2*m at high;omega
  let v := C (2:K)*q+h
  have doubledeg : (C (2:K)*q).natDegree=q.natDegree := natDegree_C_mul (by norm_num)
  have lower : h.natDegree<(C (2:K)*q).natDegree := doubledeg ▸ small
  have dv : v.natDegree=m := (natDegree_add_eq_left_of_natDegree_lt lower).trans (doubledeg.trans deg)
  have lv : v.leadingCoeff=2*q.leadingCoeff := by
    rw [show v=C 2*q+h from rfl,leadingCoeff_add_of_degree_lt' (degree_lt_degree lower),leadingCoeff_mul,leadingCoeff_C]
  have vn : v≠0 := by intro z;simp [z] at dv;omega
  have eq : r.natDegree=(v*h).natDegree := by
    rw [natDegree_mul vn hn,dv,dh]
    change m≤r.natDegree at low
    omega
  have lead : r.leadingCoeff=(v*h).leadingCoeff := by
    rw [leadingCoeff_mul,lv,lh]
    dsimp [b]
    field_simp
  refine ⟨q+h,(natDegree_add_eq_left_of_natDegree_lt small).trans deg,
    leadingCoeff_add_of_degree_lt' (degree_lt_degree small),?_⟩
  have id : p-(q+h)^2=r-v*h := by dsimp [r,v];rw [Polynomial.C_ofNat];ring
  rw [id]
  exact degree_drops (lt_of_lt_of_le mp low) eq lead

theorem polynomial_part {p : K[X]} {m : ℕ} {a : K} (mp : 0 < m) (an : a≠0)
    (dp : p.natDegree=2*m) (lead : p.leadingCoeff=a^2) :
    ∃ q : K[X], q.natDegree=m ∧ q.leadingCoeff=a ∧ (p-q^2).natDegree < m := by
  let q₀ := C a*X^m
  have d₀ : q₀.natDegree=m := natDegree_C_mul_X_pow _ _ an
  have l₀ : q₀.leadingCoeff=a := by simp [q₀]
  have high : (p-q₀^2).natDegree<2*m := by
    rw [←dp]
    exact degree_drops (by omega) (by rw [natDegree_pow,d₀,dp]) (by rw [leadingCoeff_pow,l₀,lead])
  suffices refinePart : ∀ k : ℕ, ∀ q : K[X], (p-q^2).natDegree=k → q.natDegree=m →
      q.leadingCoeff=a → k<2*m → ∃ u : K[X], u.natDegree=m ∧ u.leadingCoeff=a ∧ (p-u^2).natDegree < m by
    exact refinePart _ q₀ rfl d₀ l₀ high
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q eq deg lc cap
    by_cases done : k < m
    · exact ⟨q,deg,lc,eq.trans_lt done⟩
    obtain ⟨u,du,lu,sm⟩ := improve_approximation p q mp deg (eq ▸ Nat.le_of_not_gt done) (eq ▸ cap)
    exact ih _ (sm.trans_eq eq) u rfl du (lu.trans lc) ((sm.trans_eq eq).trans cap)

end OverField

theorem degree_drops {p q : ℚ[X]} (pos : 0<p.natDegree) (eq : p.natDegree=q.natDegree)
    (lc : p.leadingCoeff=q.leadingCoeff) : (p-q).natDegree<p.natDegree :=
  OverField.degree_drops pos eq lc

theorem improve_approximation (p q : ℚ[X]) {m : ℕ} (mp : 0 < m) (deg : q.natDegree=m)
    (low : m ≤ (p-q^2).natDegree) (high : (p-q^2).natDegree<2*m) :
    ∃ u : ℚ[X], u.natDegree=m ∧ u.leadingCoeff=q.leadingCoeff ∧
      (p-u^2).natDegree<(p-q^2).natDegree :=
  OverField.improve_approximation p q mp deg low high

theorem polynomial_part {p : ℚ[X]} {m : ℕ} {a : ℚ} (mp : 0 < m) (an : a≠0)
    (dp : p.natDegree=2*m) (lead : p.leadingCoeff=a^2) :
    ∃ q : ℚ[X], q.natDegree=m ∧ q.leadingCoeff=a ∧ (p-q^2).natDegree < m :=
  OverField.polynomial_part mp an dp lead

#print axioms polynomial_part
#print axioms OverField.polynomial_part
end
end CunninghamChain.JonesQuadraticShifts
