import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! The elementary discriminant-sign step in the Stickelberger--Swan argument.
Work over an arbitrary residue field of odd prime characteristic. -/
namespace Erdos478.JacobiClasses
variable {L : Type*} [Field L]

theorem unit_eq_legendre {p : ℕ} [Fact p.Prime] (hp : 2<p) (d : ℤ) (u : ℤˣ)
    (hd : (d : ZMod p)≠0) (h : ((u:ℤ):ZMod p)=(legendreSym p d : ZMod p)) :
    (u:ℤ)=legendreSym p d := by
  have : Fact (2<p) := ⟨hp⟩
  rcases Int.units_eq_one_or u with rfl|rfl <;>
    rcases legendreSym.eq_one_or_neg_one p hd with he|he <;>
    simp_all [ZMod.neg_one_ne_one,ZMod.neg_one_ne_one.symm]

theorem quadratic_frobenius_sign {p : ℕ} [fp : Fact p.Prime] [CharP L p] (hp : 2<p)
    (d : ℤ) (u : ℤˣ) (x : L) (hd : (d : ZMod p)≠0)
    (sq : x^2=(d:L)) (action : ((u:ℤ):L)*x=x^p) : (u:ℤ)=legendreSym p d := by
  let φ : ZMod p →+* L := ZMod.castHom (dvd_refl p) L
  have dx : (d:L)≠0 := by
    have := φ.injective.ne hd
    simpa using this
  have nx : x≠0 := by
    intro eq
    simp [eq] at sq
    exact dx sq.symm
  have odd := fp.out.odd_of_ne_two (by omega)
  have ex : p=2*(p/2)+1 := by obtain ⟨a,ha⟩ := odd;omega
  have up : ((u:ℤ):L)=(d:L)^(p/2) := by
    apply mul_right_cancel₀ nx
    calc
      ((u:ℤ):L)*x=x^p := action
      _ = (x^2)^(p/2)*x := by rw [←pow_mul,←pow_succ,←ex]
      _ = (d:L)^(p/2)*x := by rw [sq]
  apply unit_eq_legendre hp d u hd
  apply φ.injective
  rw [legendreSym.eq_pow,map_pow,map_intCast,map_intCast]
  exact up

#print axioms unit_eq_legendre
#print axioms quadratic_frobenius_sign
end Erdos478.JacobiClasses
