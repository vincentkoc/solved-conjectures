import FormalConjectures.Wikipedia.PrimesAndPerfectSquares

/-! # Local square divisors of the original values n² + 1 -/

open Finset
namespace PrimesAndPerfectSquares.SquarefreeDensity

/-- Modulo the square of an odd prime, the roots of x²+1 are a single opposite pair if nonempty. -/
theorem roots_opposite {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (x y : ZMod (p^2)) (hx : x^2+1 = 0) (hy : y^2+1 = 0) :
    y = x ∨ y = -x := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) (ZMod p)
  have lift (a : ZMod (p^2)) (ha : f a ≠ 0) : IsUnit a := by
    rw [← ZMod.natCast_zmod_val a]
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply hp.coprime_pow_of_not_dvd
    intro hd
    apply ha
    calc
      f a = f (a.val : ZMod (p^2)) := by rw [ZMod.natCast_zmod_val]
      _ = (a.val : ZMod p) := map_natCast _ _
      _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hprod : (y-x)*(y+x) = 0 := by linear_combination hy-hx
  have cancel {a b : ZMod (p^2)} (ha : IsUnit a) (h : a*b = 0) : b = 0 := by
    obtain ⟨u,rfl⟩ := ha
    simpa [← mul_assoc] using congrArg (fun z => (↑u⁻¹ : ZMod (p^2))*z) h
  by_cases h : f (y-x) = 0
  · left
    apply sub_eq_zero.mp
    apply cancel (a := y+x) _ ((mul_comm _ _).trans hprod)
    apply lift
    intro hz
    rw [map_sub,sub_eq_zero] at h
    rw [map_add,h,← two_mul] at hz
    have htwo : (2 : ZMod p) ≠ 0 := by
      change (↑(2 : ℕ) : ZMod p) ≠ 0
      exact fun hzero => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp hzero))
    have hzero := (mul_eq_zero.mp hz).resolve_left htwo
    have hbad := congrArg f hx
    simp [map_add,map_pow,hzero] at hbad
  · right
    exact eq_neg_of_add_eq_zero_left (cancel (lift _ h) hprod)

/-- The local sieve excludes at most two residue classes per prime square. -/
theorem local_count_le_two {p : ℕ} [NeZero p] (hp : p.Prime) :
    (Finset.univ.filter (fun x : ZMod (p^2) => x^2+1 = 0)).card ≤ 2 := by
  by_cases he : p = 2
  · subst p
    exact (by decide : ((Finset.univ : Finset (ZMod 4)).filter (fun x => x^2+1=0)).card ≤ 2)
  classical
  let F := Finset.univ.filter (fun x : ZMod (p^2) => x^2+1 = 0)
  change F.card ≤ 2
  rcases F.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · simp [h]
  · have hsub : F ⊆ {x,-x} := by
      intro y hy
      have ⟨_,hx'⟩ := Finset.mem_filter.mp hx
      have ⟨_,hy'⟩ := Finset.mem_filter.mp hy
      simpa only [Finset.mem_insert,Finset.mem_singleton] using roots_opposite hp he x y hx' hy'
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_insert_le x ({-x} : Finset _))

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.roots_opposite
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.local_count_le_two
