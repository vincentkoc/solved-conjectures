import CunninghamJonesRectangleWeights
import CunninghamJonesMovingBaseCount

/-! One pair of coefficient primes suffices at a fixed consecutive split.
The primes are chosen before the prime base or its exponent. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Polynomial
open scoped Classical
noncomputable section

private theorem split_witness {m w v : ℕ} (prod : w*v=m) (hw : 2 < w) (hv : 1 < v)
    (even : 2 ∣ w) (once : ¬4 ∣ m) (R S H : ℕ) :
    ∃ a ≤ m, ∃ b ≤ m, ∀ {q : ℕ} [Fact q.Prime], ¬q ∣ m →
      q ∉ oneFactors b H ∪ rectangleFactors 2 a R S → q ≤ (R+1)*(S+1)*H →
      ∀ n, ∃ p, p.Prime ∧ p ∣ w ∧ b.Prime ∧ b ∣ v ∧ JonesOrderLink (q^n) p b := by
  obtain ⟨d,wd⟩ := even
  obtain ⟨a,pa,ad⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  obtain ⟨b,pb,bv⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
  have aw : a ∣ w := wd ▸ dvd_mul_of_dvd_right ad 2
  have tw : 2 ∣ w := wd ▸ dvd_mul_right 2 d
  have am : a ∣ m := prod ▸ dvd_mul_of_dvd_left aw _
  have bm : b ∣ m := prod ▸ dvd_mul_of_dvd_right bv _
  have tm : 2 ∣ m := prod ▸ dvd_mul_of_dvd_left tw _
  have diff : 2 ≠ a := by
    rintro rfl
    obtain ⟨e,he⟩ := ad
    exact once ⟨e*v,by rw [←prod,wd,he];ring⟩
  have mp : 0 < m := prod ▸ Nat.mul_pos (by omega) (by omega)
  refine ⟨a,Nat.le_of_dvd mp am,b,Nat.le_of_dvd mp bm,?_⟩
  intro q inst reg clear cut n
  have nz {r : ℕ} (rm : r ∣ m) : (r:ZMod q) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff r q).not.mpr fun h => reg (h.trans rm)
  have so : H < orderOf (b:ZMod q) := by
    by_contra! small
    exact clear (mem_union_left _ (one_mem pb.one_lt (nz bm) small))
  have po : (R+1)*(S+1) ≤ jointOrder 2 a q := by
    by_contra! small
    exact clear (mem_union_right _ (rectangle_mem Nat.prime_two pa diff (nz tm) (nz am) small))
  rcases order_product_link Nat.prime_two pa pb (nz tm) (nz am) (nz bm) po so cut n with h|h
  · exact ⟨2,Nat.prime_two,tw,pb,bv,h⟩
  · exact ⟨a,pa,aw,pb,bv,h⟩

theorem consecutive_witness {u m : ℕ} (shape : m=u*(u+1)) (hu : 1 < u)
    (large : 6 < m) (parity : m%4=2) (R S H : ℕ) :
    ∃ a ≤ m, ∃ b ≤ m, ∀ {q : ℕ} [Fact q.Prime], ¬q ∣ m → ¬q ∣ m.totient →
      q ∉ oneFactors b H ∪ rectangleFactors 2 a R S → q ≤ (R+1)*(S+1)*H →
      ∀ n, Irreducible ((jonesSumPolynomial m (q^n)).map (Int.castRingHom ℚ)) := by
  have big : 2 < u := by
    by_contra! le
    have eq : u=2 := by omega
    rw [eq] at shape; omega
  have once : ¬4 ∣ m := by omega
  have conclude {q p s n : ℕ} [pr : Fact q.Prime] (tot : ¬q ∣ m.totient)
      (pp : p.Prime) (pu : p ∣ u) (ps : s.Prime) (sv : s ∣ u+1) (link : JonesOrderLink (q^n) p s) :
      Irreducible ((jonesSumPolynomial m (q^n)).map (Int.castRingHom ℚ)) := by
    have cop := (pr.out.coprime_iff_not_dvd.mpr tot).pow_left n
    rw [shape] at cop ⊢
    exact jones_consecutive_order_link hu (pow_pos pr.out.pos _) cop pp pu ps sv link
  by_cases even : 2 ∣ u
  · obtain ⟨a,am,b,bm,h⟩ := split_witness shape.symm big (by omega) even once R S H
    refine ⟨a,am,b,bm,?_⟩
    intro q inst reg tot clear cut n
    obtain ⟨p,pp,pu,pb,bv,link⟩ := h reg clear cut n
    exact conclude tot pp pu pb bv link
  · have prod : (u+1)*u=m := (Nat.mul_comm ..).trans shape.symm
    obtain ⟨a,am,b,bm,h⟩ := split_witness prod (by omega) hu (by omega) once R S H
    refine ⟨a,am,b,bm,?_⟩
    intro q inst reg tot clear cut n
    obtain ⟨p,pp,pv,pb,bu,link⟩ := h reg clear cut n
    exact conclude tot pb bu pp pv (swap_link link)

#print axioms consecutive_witness
end
end CunninghamChain.JonesOrderGrid
