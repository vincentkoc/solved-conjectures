import CunninghamJonesOrderGrid
import CunninghamJonesOrderCuts

/-! Large order for one coefficient prime and large joint order for two others
force an edge across the two complementary factor constants. -/
namespace CunninghamChain.JonesOrderGrid
open scoped Classical
noncomputable section

theorem swap_link {j p s : ℕ} (h : JonesOrderLink j p s) : JonesOrderLink j s p := by
  obtain ⟨p0,s0,k,kj,both⟩ := h
  exact ⟨s0,p0,k,kj,fun q hq hdiv => (both q hq hdiv).symm⟩

theorem order_product_link {a b c q G H : ℕ} [pr : Fact q.Prime]
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (na : (a:ZMod q) ≠ 0) (nb : (b:ZMod q) ≠ 0) (nc : (c:ZMod q) ≠ 0)
    (pair : G ≤ jointOrder a b q) (single : H < orderOf (c:ZMod q))
    (cutoff : q ≤ G*H) (n : ℕ) :
    JonesOrderLink (q^n) a c ∨ JonesOrderLink (q^n) b c := by
  have qp : 2 ≤ q := pr.out.two_le
  have divides {p : ℕ} (nz : (p:ZMod q) ≠ 0) : orderOf (p:ZMod q) ∣ q-1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have cop : ¬(jointOrder a b q).Coprime (orderOf (c:ZMod q)) := by
    intro h
    have prod := h.mul_dvd_of_dvd_of_dvd (Nat.lcm_dvd (divides na) (divides nb)) (divides nc)
    have top : jointOrder a b q * orderOf (c:ZMod q) ≤ q-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.out.one_lt) prod
    have target := Nat.mul_le_mul pair single.le
    omega
  obtain ⟨l,lp,lab,lc⟩ := Nat.Prime.not_coprime_iff_dvd.mp cop
  have lo : l ∣ q-1 := lab.trans (Nat.lcm_dvd (divides na) (divides nb))
  have lq : ¬l∣q := by
    intro e
    have id := (Nat.prime_dvd_prime_iff_eq lp pr.out).mp e
    have lo' := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.out.one_lt) lo
    omega
  have no {p : ℕ} (pp : p.Prime) (nz : (p:ZMod q) ≠ 0) : ¬p∣q^n := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq pp pr.out).mp (pp.dvd_of_dvd_pow h)
    exact nz ((ZMod.natCast_eq_zero_iff ..).mpr (eq ▸ dvd_refl q))
  have linked {p : ℕ} (pp : p.Prime) (nz : (p:ZMod q) ≠ 0) (lp' : l∣orderOf (p:ZMod q)) :
      JonesOrderLink (q^n) p c := by
    refine ⟨no pp nz,no pc nc,l,fun h => lq (lp.dvd_of_dvd_pow h),?_⟩
    intro v vp vq
    have eq := (Nat.prime_dvd_prime_iff_eq vp pr.out).mp (vp.dvd_of_dvd_pow vq)
    subst v
    exact ⟨lp',lc⟩
  rcases lp.dvd_mul.mp (lab.trans (Nat.lcm_dvd_mul ..)) with hp|hp
  · exact Or.inl (linked pa na hp)
  · exact Or.inr (linked pb nb hp)

theorem large_orders_link {a b c q R H : ℕ} [pr : Fact q.Prime]
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (na : (a:ZMod q) ≠ 0) (nb : (b:ZMod q) ≠ 0) (nc : (c:ZMod q) ≠ 0)
    (pair : (R+1)^2 ≤ jointOrder a b q) (single : H < orderOf (c:ZMod q))
    (cutoff : q ≤ (R+1)^2*H) (n : ℕ) :
    JonesOrderLink (q^n) a c ∨ JonesOrderLink (q^n) b c :=
  order_product_link pa pb pc na nb nc pair single cutoff n

#print axioms order_product_link
#print axioms swap_link
#print axioms large_orders_link
end
end CunninghamChain.JonesOrderGrid
