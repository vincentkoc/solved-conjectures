import CunninghamJonesCertifiedParameter

/-! At the fourth Jones parameter, all reducible degrees in the class
9 modulo 90 require the smaller monic factor constant to be two. -/
namespace CunninghamChain
open Polynomial JonesEndpointSearch JonesReflection
open scoped Polynomial

set_option maxRecDepth 12000 in
theorem nine_residue_of_reflection (cert : Excluded (reflectionParameters 9)
    ([2],[171],initialBudget (reflectionParameters 9))) {j : ℕ} (cls : j%90=9) (ne : j≠9) :
    Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ)) := by
  have hj : 0<j := by omega
  obtain ⟨deg,monic⟩ := jonesSumPolynomial_shape 342 j
  have mon := monic hj
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun h => by rw [h,natDegree_one] at deg;omega,?_⟩
  intro a b ha hb hab
  by_contra! both
  have test (a b : ℤ[X]) (ha : a.Monic) (hb : b.Monic)
      (hab : a*b=jonesSumPolynomial 342 j) (ad : a.natDegree≠0)
      (le : a.coeff 0≤b.coeff 0) : False := by
    have hdiv : a∣jonesSumPolynomial 342 j := ⟨b,hab.symm⟩
    have order := jones_factor_constant_congruence (by decide : 3≤342) hj ha (Nat.pos_of_ne_zero ad) hdiv
    have big := jones_factor_constant_gt_one (by decide : 2≤342) ha hdiv (Nat.pos_of_ne_zero ad)
    let u := (a.coeff 0).toNat
    let v := (b.coeff 0).toNat
    have au : a.coeff 0=(u:ℤ) := by have := order.1;dsimp [u];omega
    have bv : b.coeff 0=(v:ℤ) := by have := order.1;dsimp [v];omega
    have prod : u*v=342 := by
      have eq : a.coeff 0*b.coeff 0=342 := by
        simpa [jonesSumPolynomial,mul_coeff_zero,finsetSum_coeff,coeff_X_pow] using
          congrArg (fun f : ℤ[X] => f.coeff 0) hab
      rw [au,bv] at eq
      exact_mod_cast eq
    have uv : u≤v := by omega
    have sz : u<19 := by nlinarith [Nat.mul_le_mul_left u uv,sq_nonneg ((u:ℤ)-19)]
    have dv : u∣342 := prod ▸ dvd_mul_right u v
    have tab : ∀ a : Fin 19, 1<a.val → a.val∣342 →
        (a.val:ZMod 341)^90=1 ∧ ((a.val:ZMod 341)^10=1 → a.val=2) := by decide
    have gb : 1<u := by rw [au,Int.natAbs_natCast] at big;exact big
    obtain ⟨per,only⟩ := tab ⟨u,sz⟩ gb dv
    have e : (u:ZMod 341)^(j+1)=1 := by simpa [au] using order.2
    rw [show j+1=90*(j/90)+10 by omega,pow_add,pow_mul,per,one_pow,one_mul] at e
    have eq : u=2 := only e
    exact ne (reflected_two_factor_degree (by decide : 5≤9) (by decide) hj cert ha hb hab (by rw [au,eq];rfl))
  rcases le_total (a.coeff 0) (b.coeff 0) with h|h
  · exact test a b ha hb hab both.1 h
  · exact test b a hb ha (mul_comm a b ▸ hab) both.2 h

#print axioms nine_residue_of_reflection
end CunninghamChain
