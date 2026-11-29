import CunninghamJonesCommonOrder

/-! Certified finite-field orders for a mixed-prime family of Jones degrees. -/
namespace CunninghamChain.JonesMixedOrders

set_option maxRecDepth 12000

def pool : ℕ := 53*(521*(547*677))

private theorem orders_of_powers {q a b e f : ℕ} (pr : q.Prime)
    (p2 : ¬q∣2) (p3 : ¬q∣3) (p19 : ¬q∣19)
    (d2 : q-1∣a*2^b) (d13 : q-1∣e*13^f)
    (x : (2:ZMod q)^a≠1) (y : (3:ZMod q)^a≠1)
    (z : (2:ZMod q)^e≠1) (w : (19:ZMod q)^e≠1) :
    (2∣orderOf (2:ZMod q) ∧ 2∣orderOf (3:ZMod q)) ∧
    (13∣orderOf (2:ZMod q) ∧ 13∣orderOf (19:ZMod q)) :=
  ⟨⟨prime_dvd_order_of_modular_power pr (by decide) p2 d2 x,
      prime_dvd_order_of_modular_power pr (by decide) p3 d2 y⟩,
    ⟨prime_dvd_order_of_modular_power pr (by decide) p2 d13 z,
      prime_dvd_order_of_modular_power pr (by decide) p19 d13 w⟩⟩

theorem pool_orders {q : ℕ} (qp : q.Prime) (dv : q∣pool) :
    (2∣orderOf (2:ZMod q) ∧ 2∣orderOf (3:ZMod q)) ∧
    (13∣orderOf (2:ZMod q) ∧ 13∣orderOf (19:ZMod q)) := by
  simp only [pool,qp.dvd_mul,Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 53),
    Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 521),
    Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 547),
    Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 677)] at dv
  rcases dv with rfl|rfl|rfl|rfl
  · apply orders_of_powers (a:=13) (b:=2) (e:=4) (f:=1) <;> decide
  · apply orders_of_powers (a:=65) (b:=3) (e:=40) (f:=1) <;> decide
  · apply orders_of_powers (a:=273) (b:=1) (e:=42) (f:=1) <;> decide
  · apply orders_of_powers (a:=169) (b:=2) (e:=4) (f:=2) <;> decide

/-- Any single divisor common to all orders for coefficient 342 and the
degree 547·677 is one. -/
theorem shared_divisor_trivial {k : ℕ}
    (h : ∀ p : ℕ,p.Prime → p∣342 → ∀ q : ℕ,q.Prime → q∣547*677 → k∣orderOf (p:ZMod q)) : k=1 := by
  have a := (h 3 (by decide) (by decide) 547 (by decide) (by decide)).trans
    (orderOf_dvd_of_pow_eq_one (by decide : (3:ZMod 547)^14=1))
  have b := (h 19 (by decide) (by decide) 547 (by decide) (by decide)).trans
    (orderOf_dvd_of_pow_eq_one (by decide : (19:ZMod 547)^273=1))
  have c := (h 2 (by decide) (by decide) 677 (by decide) (by decide)).trans
    (orderOf_dvd_of_pow_eq_one (by decide : (2:ZMod 677)^676=1))
  exact Nat.dvd_one.mp (show k∣Nat.gcd (Nat.gcd 14 273) 676 from Nat.dvd_gcd (Nat.dvd_gcd a b) c)

#print axioms pool_orders
#print axioms shared_divisor_trivial
end CunninghamChain.JonesMixedOrders
