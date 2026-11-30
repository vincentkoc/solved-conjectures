import CunninghamJonesDyadicMultiplicityCases

/-! Divisibility at all conjugates forces every primary power in the binary reduction. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem primary_power_of_root_bound {a h d : ℕ} (odd : Odd d) {g : Binary}
    (hg : g∈normalizedFactors ((finiteModel (4*a+2) (2^h*d)).map PadicInt.toZMod))
    {W : ℤ[X]} (bound : ∀ z∈((finiteModel (4*a+2) (2^h*d)).map closureMap).roots,
      ‖atRoot z W‖≤(2:ℝ)⁻¹) :
    g^binaryWeight g ((finiteModel (4*a+2) (2^h*d)).map PadicInt.toZMod)∣W.map (reduction 1) := by
  let F := finiteModel (4*a+2) (2^h*d)
  let e := binaryWeight g (F.map PadicInt.toZMod)
  have jp : 0<2^h*d := Nat.mul_pos (by positivity) odd.pos
  have fm : F.Monic := finite_monic jp
  obtain ⟨gi,gm,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hg
  obtain ⟨q,⟨hq,gq⟩,_⟩ := finite_exact_blocks jp hg
  obtain ⟨qi,qm,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hq
  obtain ⟨eq,am,ad⟩ := integral_member fm hq
  let f := algebraMap ℚ_[2] Dyadic
  obtain ⟨z,root⟩ := IsAlgClosed.exists_root (q.map f)
    (by rw [degree_map_eq_of_injective f.injective];exact (degree_pos_of_irreducible qi).ne')
  have hz : z∈(q.map f).roots := (mem_roots (qm.map _).ne_zero).mpr root
  have src : z∈((integralRepresentative q).map closureMap).roots := by
    rwa [closureMap,←map_map,eq]
  have full := Multiset.mem_of_le (roots.le_of_dvd (fm.map closureMap).ne_zero
    (Polynomial.map_dvd closureMap ad)) src
  have zp := finite_divisor_bounded jp ad z src
  have detect := root_residue_test am (by rwa [eq]) gi gq src zp
  apply residual_power_obstruction zp detect _ (bound z full)
  intro more
  rcases repeated_weight_alternatives odd (rfl : e=binaryWeight g (F.map PadicInt.toZMod)) more with
    ⟨one,_,hh⟩ | ⟨ne,mem,exp⟩
  · subst g
    have dg := (finite_block_degree jp hq gi gm gq).2
    have linear : (X-1:Binary).natDegree=1 := by simpa using natDegree_X_sub_C (1:ZMod 2)
    have eqdeg : q.natDegree=e := by simpa only [linear,mul_one] using dg
    exact unity_residue_scale hh more hq gq eqdeg hz zp detect odd.pos
  · have yn : (X^d-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero odd.pos (1:ZMod 2)
    have div := ((Polynomial.mem_normalizedFactors_iff yn).mp mem).2.2
    have non : ¬g∣X-1 := by
      intro sub
      have im : Irreducible (X-1:Binary) := by simpa using irreducible_X_sub_C (1:ZMod 2)
      have mm : (X-1:Binary).Monic := by simpa using monic_X_sub_C (1:ZMod 2)
      exact ne (eq_of_monic_of_associated gm mm (gi.associated_of_dvd im sub))
    change ‖atRoot z (residueLift g)‖^e=_
    rw [exp]
    exact nonlinear_residue_scale odd (exp ▸ more) hq gi gq div non hz zp detect

#print axioms primary_power_of_root_bound
end
end CunninghamChain.JonesFactorCounting
