import CunninghamJonesConsecutiveOrderLink

/-! A fourth-parameter family in which the forced split is obstructed,
although the full order graph can have an isolated coefficient prime. -/
namespace CunninghamChain.JonesMixedOrders
open Polynomial SimpleGraph
open scoped Polynomial
set_option maxRecDepth 12000

private theorem pair_orders {q : ℕ} (pr : q.Prime) (h : q∣89*331) :
    11∣orderOf (3:ZMod q) ∧ 11∣orderOf (19:ZMod q) := by
  simp only [pr.dvd_mul,Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 89),
    Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 331)] at h
  rcases h with rfl|rfl
  · constructor <;> apply prime_dvd_order_of_modular_power (a:=8) (b:=1) <;> decide
  · constructor <;> apply prime_dvd_order_of_modular_power (a:=30) (b:=1) <;> decide

theorem fourth_isolated_mixed_degrees {j n : ℕ} (dj : j∣(89*331)^n) :
    Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ)) := by
  have miss {p : ℕ} (pr : p.Prime) (no : ¬p∣89*331) : ¬p∣j :=
    fun h => no (pr.dvd_of_dvd_pow (h.trans dj))
  apply jones_fourth_crossing_link (Nat.pos_of_dvd_of_pos dj (pow_pos (by decide) n)) Nat.prime_three (by decide)
  exact ⟨miss Nat.prime_three (by decide),miss (by decide : Nat.Prime 19) (by decide),
    11,miss (by decide : Nat.Prime 11) (by decide),fun q pr h => pair_orders pr (pr.dvd_of_dvd_pow (h.trans dj))⟩

theorem fourth_disconnected_example : ¬(jonesOrderGraph 342 (89*331)).Preconnected := by
  let x : JonesCoeffPrime 342 := ⟨2,Nat.prime_two,by decide⟩
  let y : JonesCoeffPrime 342 := ⟨3,Nat.prime_three,by decide⟩
  have ne : x≠y := by intro h;have e := congrArg Subtype.val h;exact (by decide : (2:ℕ)≠3) e
  have empty : (jonesOrderGraph 342 (89*331)).neighborSet x=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z adj
    change (jonesOrderGraph 342 (89*331)).Adj x z at adj
    obtain ⟨_,_,_,k,miss,ord⟩ := adj
    have lo := (ord 89 (by decide) (by decide)).1.trans
      (orderOf_dvd_of_pow_eq_one (by decide : (2:ZMod 89)^11=1))
    have hi := (ord 331 (by decide) (by decide)).1.trans
      (orderOf_dvd_of_pow_eq_one (by decide : (2:ZMod 331)^30=1))
    have one := Nat.dvd_one.mp (show k∣Nat.gcd 11 30 from Nat.dvd_gcd lo hi)
    exact miss (one ▸ one_dvd _)
  exact fun h => not_reachable_of_neighborSet_left_eq_empty ne empty (h x y)

#print axioms fourth_isolated_mixed_degrees
#print axioms fourth_disconnected_example
end CunninghamChain.JonesMixedOrders
