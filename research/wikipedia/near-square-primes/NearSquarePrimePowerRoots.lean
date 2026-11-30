import NearSquarePrimitiveDivisors

/-! An odd prime power has at most two quadratic residue classes that can divide n²+1. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors

theorem two_root_classes {p k : ℕ} (hp : p.Prime) (odd : 2 < p) (hk : 0 < k)
    {x y : ℤ} (hx : (p:ℤ)^k ∣ x^2+1) (hy : (p:ℤ)^k ∣ y^2+1) :
    (p:ℤ)^k ∣ x-y ∨ (p:ℤ)^k ∣ x+y := by
  have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have prod : (p:ℤ)^k ∣ (x-y)*(x+y) := by
    rw [show (x-y)*(x+y) = (x^2+1)-(y^2+1) by ring]
    exact dvd_sub hx hy
  by_cases left : (p:ℤ) ∣ x-y
  · left
    apply prime.pow_dvd_of_dvd_mul_right k _ prod
    intro right
    have sum : (p:ℤ) ∣ 2*x := by
      rw [show 2*x = (x-y)+(x+y) by ring]
      exact dvd_add left right
    have nd2 : ¬(p:ℤ) ∣ 2 := by
      intro d
      have h : p ∣ 2 := by exact_mod_cast d
      exact (not_le.mpr odd) (Nat.le_of_dvd (by decide) h)
    have dx := (prime.dvd_mul.mp sum).resolve_left nd2
    have d1 := (dvd_pow_self (p:ℤ) hk.ne').trans hx
    have ds : (p:ℤ) ∣ x^2 := dvd_pow dx (by decide : 2≠0)
    have one : (p:ℤ) ∣ 1 := by simpa using dvd_sub d1 ds
    exact prime.not_isUnit (isUnit_of_dvd_one one)
  · exact Or.inr (prime.pow_dvd_of_dvd_mul_left k left prod)

theorem root_count {p k : ℕ} [NeZero p] (hp : p.Prime) (odd : 2 < p) (hk : 0 < k) :
    (Finset.univ.filter (fun x : ZMod (p^k) => x^2 = -1)).card ≤ 2 := by
  classical
  let A := Finset.univ.filter (fun x : ZMod (p^k) => x^2 = -1)
  by_cases hempty : A.Nonempty
  · obtain ⟨y,hy⟩ := hempty
    apply (Finset.card_le_card (s := A) (t := {y,-y}) ?_).trans Finset.card_le_two
    intro x hx
    have lift (z : ZMod (p^k)) (hz : z ∈ A) : (p:ℤ)^k ∣ (z.val:ℤ)^2+1 := by
      have root := (Finset.mem_filter.mp hz).2
      have zz : (((z.val:ℤ)^2+1 : ℤ) : ZMod (p^k)) = 0 := by push_cast; simp [root]
      simpa using (CharP.intCast_eq_zero_iff (ZMod (p^k)) (p^k) _).mp zz
    rcases two_root_classes hp odd hk (lift x hx) (lift y hy) with e|e
    · have d : ((p^k:ℕ):ℤ) ∣ (x.val:ℤ)-y.val := by simpa using e
      have z := (CharP.intCast_eq_zero_iff (ZMod (p^k)) (p^k) _).mpr d
      push_cast at z
      simp only [ZMod.natCast_zmod_val] at z
      simp [sub_eq_zero.mp z]
    · have d : ((p^k:ℕ):ℤ) ∣ (x.val:ℤ)+y.val := by simpa using e
      have z := (CharP.intCast_eq_zero_iff (ZMod (p^k)) (p^k) _).mpr d
      push_cast at z
      simp only [ZMod.natCast_zmod_val] at z
      simp [add_eq_zero_iff_eq_neg.mp z]
  · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)).le.trans (by decide : 0 ≤ 2)

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.two_root_classes
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.root_count

end PrimesAndPerfectSquares.PrimitiveFactors
