import CunninghamJonesCertifiedParameter

/-! Reflection with an arithmetic test on the smaller of two complementary constants. -/
namespace CunninghamChain.JonesCompositeReflection
open Polynomial JonesEndpointSearch JonesReflection
open scoped Polynomial

/-- Incompatible consecutive exponents from two residues with a power equal to minus one. -/
theorem exclude_by_parity {m u v p k l j : ℕ} (pd : p ∣ m-1)
    (np : (-1 : ZMod p) ≠ 1) (nv : (-1 : ZMod v) ≠ 1)
    (shift : (u:ZMod p)^k = -1) (cross : ((u:ZMod v)^2)^l = -1)
    (hs : (u:ZMod (m-1))^(j+1)=1) (hc : ((u:ZMod v)^2)^j=1) : False := by
  have upper := congrArg (ZMod.castHom pd (ZMod p)) hs
  simp only [map_pow,map_natCast,map_one] at upper
  rcases Nat.even_or_odd j with even | odd
  · have eq := congrArg (fun x : ZMod p => x^k) upper
    simp only [←pow_mul,one_pow] at eq
    rw [Nat.mul_comm,pow_mul,shift,(even.add_one).neg_one_pow] at eq
    exact np eq
  · have eq := congrArg (fun x : ZMod v => x^l) hc
    change (((u:ZMod v)^2)^j)^l=1^l at eq
    rw [←pow_mul,Nat.mul_comm,pow_mul,cross,odd.neg_one_pow,one_pow] at eq
    exact nv eq

/-- A checked reflected-coefficient tree suffices whenever the two modular constraints
force the smaller constant of any nontrivial split to be two. -/
theorem classify {t : ℕ} (ht : 5≤t) (ho : Odd t)
    (cert : Excluded (reflectionParameters t)
      ([2],[((2^t+1)/3:ℕ)],initialBudget (reflectionParameters t)))
    (force : ∀ u v j : ℕ, 1<u → u≤v → u*v=jonesConstant t →
      (u:ZMod (jonesConstant t-1))^(j+1)=1 → ((u:ZMod v)^2)^j=1 → u=2)
    (j : ℕ) (hj : 0<j) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) ↔ j≠t := by
  let m := jonesConstant t
  have hm : 3 ≤ m := by
    have := Nat.pow_le_pow_right (by decide : 0<2) ht
    dsimp [m,jonesConstant];omega
  constructor
  · rintro hi rfl
    have hr := (jones_rational_root_iff j j (by omega) ho hj (by nlinarith) (-2)).mpr ⟨rfl,rfl⟩
    have hd := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root hi hr)
    rw [natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape _ _).1] at hd
    change j=1 at hd
    omega
  · intro ne
    obtain ⟨deg,mon⟩ := jonesSumPolynomial_shape m j
    have monic := mon hj
    apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic.isPrimitive).mp
    apply monic.irreducible_iff_natDegree.mpr
    refine ⟨fun h => by rw [h,natDegree_one] at deg;omega,?_⟩
    intro A B ha hb hab
    by_contra! nz
    have bad (A B : ℤ[X]) (ha : A.Monic) (hb : B.Monic) (eq : A*B=jonesSumPolynomial m j)
        (ad : A.natDegree≠0) (le : A.coeff 0≤B.coeff 0) : False := by
      have dvd : A ∣ jonesSumPolynomial m j := ⟨B,eq.symm⟩
      obtain ⟨pos,shift⟩ := jones_factor_constant_congruence hm hj ha (Nat.pos_of_ne_zero ad) dvd
      have big := jones_factor_constant_gt_one (by omega : 2 ≤ m) ha dvd (Nat.pos_of_ne_zero ad)
      let u := (A.coeff 0).toNat
      let v := (B.coeff 0).toNat
      have au : A.coeff 0=(u:ℤ) := by dsimp [u];omega
      have bv : B.coeff 0=(v:ℤ) := by dsimp [v];omega
      rw [au,Int.natAbs_natCast] at big
      have prod : A.coeff 0*B.coeff 0=(m:ℤ) := by
        simpa [jonesSumPolynomial,mul_coeff_zero,finsetSum_coeff,coeff_X_pow] using
          congrArg (fun f : ℤ[X] => f.coeff 0) eq
      rw [au,bv] at prod
      have sq := congrArg (fun x : ZMod v => x^2)
        (jones_factor_complementary_modulus hj (by omega : 1<v) ha eq bv)
      simp only [mul_pow,←pow_mul,au,Int.cast_natCast,one_pow] at sq
      rw [Nat.mul_comm (A.natDegree*j) 2,pow_mul,neg_one_sq,one_pow,one_mul] at sq
      have two := force u v j big (by omega) (by exact_mod_cast prod)
        (by simpa only [au,Int.cast_natCast] using shift)
        (by simpa only [←pow_mul,Nat.mul_comm 2 j] using sq)
      exact ne (reflected_two_factor_degree ht ho hj cert ha hb eq (by rw [au,two];rfl))
    rcases le_total (A.coeff 0) (B.coeff 0) with h|h
    · exact bad A B ha hb hab nz.1 h
    · exact bad B A hb ha ((mul_comm B A).trans hab) nz.2 h

#print axioms exclude_by_parity
#print axioms classify
end CunninghamChain.JonesCompositeReflection
