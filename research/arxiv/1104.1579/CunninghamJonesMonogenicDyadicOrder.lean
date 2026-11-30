import CunninghamJonesLocalDenominatorBounds
import CunninghamJonesIntegralRootNorms

/-! The Jones power order over the dyadic integers is the full integral closure. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial AdjoinRoot
open scoped Polynomial Classical
noncomputable section

abbrev dyadicEquation (m j : ℕ) := (finiteModel m j).map embedTwo

private theorem root_evaluation_zero {m j : ℕ} {z : Dyadic}
    (hz : z∈((jonesSumPolynomial m j).map (Int.castRingHom Dyadic)).roots) :
    (dyadicEquation m j).eval₂ (algebraMap ℚ_[2] Dyadic) z=0 := by
  rw [←eval_map,dyadicEquation,map_map,finite_map_int]
  exact isRoot_of_mem_roots hz

theorem maximal_jones_power_order (a : ℕ) {j : ℕ} (jp : 0<j) :
    integralClosure ℤ_[2] (AdjoinRoot (dyadicEquation (4*a+2) j)) =
      Algebra.adjoin ℤ_[2] {AdjoinRoot.root (dyadicEquation (4*a+2) j)} := by
  let F := finiteModel (4*a+2) j
  let Q := dyadicEquation (4*a+2) j
  have fm : F.Monic := finite_monic jp
  have gen : IsIntegral ℤ_[2] (AdjoinRoot.root Q) := by
    refine ⟨F,fm,?_⟩
    change aeval (AdjoinRoot.root Q) F=0
    rw [AdjoinRoot.aeval_eq_of_algebra]
    exact AdjoinRoot.mk_self
  apply le_antisymm _ (adjoin_le_integralClosure gen)
  intro y hy
  obtain ⟨W,hw⟩ := AdjoinRoot.mk_surjective (g:=Q) y
  let V := W %ₘ Q
  have rem : AdjoinRoot.mk Q V=y := by
    have eq := congrArg (AdjoinRoot.mk Q) (modByMonic_add_div W Q)
    simpa only [map_add,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero,hw] using eq
  have d : V.degree<(jonesSumPolynomial (4*a+2) j).degree := by
    have v := degree_modByMonic_lt W (fm.map embedTwo)
    have qm : Q=(jonesSumPolynomial (4*a+2) j).map (Int.castRingHom ℚ_[2]) := finite_map_int _ _ _
    change V.degree<Q.degree at v
    rwa [qm,((jonesSumPolynomial_shape _ _).2 jp).degree_map] at v
  obtain ⟨A,ha⟩ := integral_coordinates_of_values jp d (by
    intro z hz
    let H := AdjoinRoot.lift (algebraMap ℚ_[2] Dyadic) z (root_evaluation_zero hz)
    have comp : H.comp (algebraMap ℤ_[2] (AdjoinRoot Q))=closureMap := by
      ext b
      exact AdjoinRoot.lift_of (f:=Q) (root_evaluation_zero hz)
    obtain ⟨G,gm,hG⟩ := (show IsIntegral ℤ_[2] y from hy)
    apply integral_equation_norm gm
    have ev := congrArg H hG
    rw [hom_eval₂,map_zero,comp,←rem] at ev
    exact ev)
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨A,?_⟩
  change aeval (AdjoinRoot.root Q) A=y
  rw [AdjoinRoot.aeval_eq_of_algebra]
  change AdjoinRoot.mk Q (A.map embedTwo)=y
  rwa [ha]

theorem odd_parameter_power_order {t j : ℕ} (odd : Odd t) (jp : 0<j) :
    integralClosure ℤ_[2] (AdjoinRoot (dyadicEquation (jonesConstant t) j)) =
      Algebra.adjoin ℤ_[2] {AdjoinRoot.root (dyadicEquation (jonesConstant t) j)} := by
  obtain ⟨a,eq⟩ := jones_constant_two_mod_four odd
  rw [eq]
  exact maximal_jones_power_order a jp

#print axioms maximal_jones_power_order
#print axioms odd_parameter_power_order
end
end CunninghamChain.JonesFactorCounting
