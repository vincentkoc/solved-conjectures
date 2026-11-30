import CunninghamJonesFiniteWildResidues

/-! A factorization over the dyadic integers keeps each entire primary residue block on one side. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial
noncomputable section

theorem finite_eval_one (m j : ℕ) : (finiteModel m j).eval 1=(m:ℤ_[2])+j := by
  simp [finiteModel,jonesSumPolynomial,Polynomial.eval_map,Polynomial.eval₂_finsetSum]

set_option maxHeartbeats 700000 in
theorem finite_no_common_factor {a j : ℕ} (jp : 0<j) {A B : DyadicPolynomial}
    (sub : A*B∣finiteModel (4*a+2) j) {g : Binary} (irr : Irreducible g)
    (left : g∣A.map PadicInt.toZMod) (right : g∣B.map PadicInt.toZMod) : False := by
  have p := Polynomial.map_dvd PadicInt.toZMod sub
  rw [Polynomial.map_mul] at p
  have twice := (mul_dvd_mul left right).trans p
  have full : g*g∣X*(X^j-1) := by
    rw [←finite_binary a j]
    exact twice.trans (dvd_mul_left _ _)
  by_cases x : g∣X
  · have xg := (irr.associated_of_dvd irreducible_X x).symm.dvd
    exact no_binary_double_zero jp ((mul_dvd_mul xg xg).trans full)
  have cop := irr.coprime_iff_not_dvd.mpr x
  have gg : g*g∣X^j-1 := (cop.mul_left cop).dvd_of_dvd_mul_left full
  rcases Nat.even_or_odd j with even|odd
  · obtain ⟨n,hn⟩ := even
    have eq : j=2*n := by omega
    clear hn
    subst j
    have power : g∣X^n-1 := irr.prime.dvd_of_dvd_pow (n:=2) (by
      have single := (dvd_mul_right g g).trans gg
      have eq : (X^(2*n)-1:Binary)=(X^n-1)^2 := by simpa using odd_part_binary n 1
      exact eq ▸ single)
    have divides := finite_second_order irr.ne_zero left right sub power
    have irrOne : Irreducible (X-1:Binary) := by simpa using irreducible_X_sub_C (1:ZMod 2)
    have og := (irr.associated_of_dvd irrOne divides).symm.dvd
    have oa := og.trans left
    have ob := og.trans right
    rcases Nat.even_or_odd n with h|h
    · obtain ⟨k,hk⟩ := h
      have num : (4:ℤ_[2])∣(finiteModel (4*a+2) (2*n)).eval 1 := by
        obtain ⟨u,hu⟩ := eval_one_even oa
        obtain ⟨v,hv⟩ := eval_one_even ob
        obtain ⟨D,hD⟩ := sub
        rw [hD,eval_mul,eval_mul,hu,hv]
        exact ⟨u*v*D.eval 1,by ring⟩
      rw [finite_eval_one] at num
      have bad := int_dvd_of_dyadic (e:=2) (N:=4*(a:ℤ)+2+2*n) (by push_cast;norm_num at num ⊢;exact num)
      norm_num at bad
      omega
    · apply no_binary_triple_one h
      rw [←finite_binary a (2*n),pow_succ,pow_two]
      have cap := (mul_dvd_mul oa ob).trans p
      simpa only [mul_comm] using mul_dvd_mul (dvd_refl (X-1:Binary)) cap
  · have sf := (X_pow_sub_one_separable_iff.mpr (ZMod.natCast_ne_zero_iff_odd.mpr odd)).squarefree
    exact irr.not_isUnit (sf g gg)

theorem finite_factor_reductions_coprime {a j : ℕ} (jp : 0<j) {A B : DyadicPolynomial}
    (sub : A*B∣finiteModel (4*a+2) j) :
    IsCoprime (A.map PadicInt.toZMod) (B.map PadicInt.toZMod) := by
  have nz : ¬(A.map PadicInt.toZMod=0 ∧ B.map PadicInt.toZMod=0) := by
    rintro ⟨az,bz⟩
    exact finite_no_common_factor jp sub (g:=X) irreducible_X (az ▸ dvd_zero _) (bz ▸ dvd_zero _)
  apply isCoprime_of_dvd _ _ nz
  intro c hc cz left right
  obtain ⟨g,irr,dg⟩ := WfDvdMonoid.exists_irreducible_factor hc cz
  exact finite_no_common_factor jp sub irr (dg.trans left) (dg.trans right)

#print axioms finite_factor_reductions_coprime
end
end CunninghamChain.JonesFactorCounting
