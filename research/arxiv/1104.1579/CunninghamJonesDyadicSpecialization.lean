import CunninghamJonesFiniteDyadicDegrees
import CunninghamJonesFiniteWildClass
import CunninghamJonesLinearClassNorms

/-! Specialization of the finite dyadic factorization to the genuine odd Jones parameters. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

theorem jones_constant_two_mod_four {t : ℕ} (odd : Odd t) :
    ∃ a : ℕ,jonesConstant t=4*a+2 := by
  have relation := JonesDyadic.constant_relation odd
  have even : 2∣2^t := dvd_pow_self 2 odd.pos.ne'
  obtain ⟨k,hk⟩ := even
  rw [hk] at relation
  exact ⟨jonesConstant t-k-1,by omega⟩

abbrev localJones (t j : ℕ) : LocalPolynomial :=
  (jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ_[2])

abbrev binaryJones (t j : ℕ) : Binary :=
  (jonesSumPolynomial (jonesConstant t) j).map (reduction 1)

theorem finite_jones_maps (t j : ℕ) :
    (finiteModel (jonesConstant t) j).map embedTwo=localJones t j ∧
    (finiteModel (jonesConstant t) j).map PadicInt.toZMod=binaryJones t j := by
  constructor
  · unfold finiteModel;rw [map_map];congr 1
  · unfold finiteModel;rw [map_map];congr 1;exact Subsingleton.elim _ _

theorem odd_jones_primary_degree {t j : ℕ} (odd : Odd t) (jp : 0<j) {g : Binary}
    (hg : g∈normalizedFactors (binaryJones t j)) :
    ∃! q : LocalPolynomial, q∈normalizedFactors (localJones t j) ∧ g∣blockReduction q ∧
      blockReduction q=g^(binaryWeight g (binaryJones t j)) ∧
      q.natDegree=binaryWeight g (binaryJones t j)*g.natDegree := by
  obtain ⟨a,ha⟩ := jones_constant_two_mod_four odd
  obtain ⟨lm,bm⟩ := finite_jones_maps t j
  rw [ha] at lm bm
  rw [←bm] at hg ⊢
  rw [←lm]
  have fm := finite_monic (m:=4*a+2) jp
  obtain ⟨gi,gm,_⟩ := (Polynomial.mem_normalizedFactors_iff (fm.map _).ne_zero).mp hg
  obtain ⟨q,⟨hq,gq⟩,unique⟩ := finite_exact_blocks jp hg
  have deg := finite_block_degree jp hq gi gm gq
  exact ⟨q,⟨hq,gq,deg⟩,fun r hr => unique r ⟨hr.1,hr.2.1⟩⟩

#print axioms odd_jones_primary_degree
#print axioms jones_constant_two_mod_four
end
end CunninghamChain.JonesFactorCounting
