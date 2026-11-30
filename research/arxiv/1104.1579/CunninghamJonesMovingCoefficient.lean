import CunninghamJonesGridBudget
import CunninghamJonesGridLinks
import CunninghamJonesConsecutiveOrderLink

/-! A coefficient congruent to two modulo four has a distinguished base two
on one side of any consecutive factor split. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Polynomial
open scoped Classical
noncomputable section

private theorem crossing {m w v q R H : ℕ} [pr : Fact q.Prime] (n : ℕ)
    (wm : w*v=m) (hw : 2 < w) (hv : 1 < v) (even : 2∣w) (once : ¬4∣m)
    (regular : ¬q∣m) (clear : q∉budgets m R H) (cut : q ≤ (R+1)^2*H) :
    ∃ a b : ℕ, a.Prime ∧ a∣w ∧ b.Prime ∧ b∣v ∧ JonesOrderLink (q^n) a b := by
  obtain ⟨d,wd⟩ := even
  obtain ⟨a,pa,ad⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  obtain ⟨b,pb,bv⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
  have aw : a∣w := wd ▸ dvd_mul_of_dvd_right ad 2
  have am : a∣m := wm ▸ dvd_mul_of_dvd_left aw _
  have bm : b∣m := wm ▸ dvd_mul_of_dvd_right bv _
  have tm : 2∣m := wm ▸ dvd_mul_of_dvd_left (wd ▸ dvd_mul_right 2 d) _
  have diff : 2 ≠ a := by
    rintro rfl
    obtain ⟨e,he⟩ := ad
    exact once ⟨e*v,by rw [←wm,wd,he];ring⟩
  have pos : 0 < m := by rw [←wm];positivity
  have nz {r : ℕ} (dr : r∣m) : (r:ZMod q) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff r q).not.mpr fun qr => regular (qr.trans dr)
  have sing : H < orderOf (b:ZMod q) := by
    by_contra! small
    exact clear (mem_biUnion.mpr ⟨b,Nat.mem_primeFactors.mpr ⟨pb,bm,pos.ne'⟩,
      mem_union_left _ (one_mem pb.one_lt (nz bm) small)⟩)
  have pair : (R+1)^2 ≤ jointOrder 2 a q := by
    by_contra! small
    exact clear (mem_biUnion.mpr ⟨a,Nat.mem_primeFactors.mpr ⟨pa,am,pos.ne'⟩,
      mem_union_right _ (two_mem Nat.prime_two pa diff (nz tm) (nz am) small)⟩)
  rcases large_orders_link Nat.prime_two pa pb (nz tm) (nz am) (nz bm) pair sing cut n with h|h
  · exact ⟨2,b,Nat.prime_two,wd ▸ dvd_mul_right 2 d,pb,bv,h⟩
  · exact ⟨a,b,pa,aw,pb,bv,h⟩

theorem irreducible_at_base {m q R H : ℕ} [pr : Fact q.Prime] (large : 6 < m)
    (parity : m%4=2) (regular : ¬q∣m) (tot : ¬q∣m.totient)
    (clear : q∉budgets m R H) (cut : q ≤ (R+1)^2*H) (n : ℕ) :
    Irreducible ((jonesSumPolynomial m (q^n)).map (Int.castRingHom ℚ)) := by
  have cop : (q^n).Coprime m.totient := (pr.out.coprime_iff_not_dvd.mpr tot).pow_left n
  have deg := pow_pos pr.out.pos n
  by_contra red
  obtain ⟨u,hu,shape⟩ := JonesRoughDegrees.consecutive_of_reducible (by omega) deg cop red
  have once : ¬4∣m := by omega
  have bot : 2 < u := by
    by_contra! small
    have two : u=2 := by omega
    rw [two] at shape
    omega
  by_cases even : 2∣u
  · obtain ⟨a,b,ap,au,bp,bv,link⟩ := crossing n shape.symm bot (by omega) even once regular clear cut
    apply red
    rw [shape] at cop ⊢
    exact jones_consecutive_order_link hu deg cop ap au bp bv link
  · have e' : 2∣u+1 := by omega
    have prod : (u+1)*u=m := (Nat.mul_comm ..).trans shape.symm
    obtain ⟨a,b,ap,av,bp,bu,link⟩ := crossing n prod (by omega) hu e' once regular clear cut
    apply red
    rw [shape] at cop ⊢
    exact jones_consecutive_order_link hu deg cop bp bu ap av (swap_link link)

#print axioms irreducible_at_base
end
end CunninghamChain.JonesOrderGrid
