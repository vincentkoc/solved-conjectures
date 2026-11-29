import HosoyaGoldenConductorFive
import HosoyaGoldenPhaseEmbedding

/-! Degree of the golden cyclotomic phase over the rationals. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial IsCyclotomicExtension HosoyaEvenRadicals HosoyaRadicalClasses
noncomputable section

theorem golden_phase_degree {n : ℕ} (hn : 0<n) :
    Module.finrank ℚ (CyclotomicField n Golden) = (if 5∣n then 1 else 2)*n.totient := by
  let F := CyclotomicField n ℚ
  let E := CyclotomicField n Golden
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n:ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  let : NeZero (n:Golden) := ⟨by exact_mod_cast hn.ne'⟩
  let : IsCyclotomicExtension {n} ℚ F := CyclotomicField.isCyclotomicExtension n ℚ
  let : IsCyclotomicExtension {n} Golden E := CyclotomicField.isCyclotomicExtension n Golden
  let : FiniteDimensional ℚ F := IsCyclotomicExtension.finiteDimensional {n} ℚ F
  let : FiniteDimensional Golden E := IsCyclotomicExtension.finiteDimensional {n} Golden E
  let : FiniteDimensional ℚ E := Module.Finite.trans Golden E
  obtain ⟨z,pz⟩ := exists_isPrimitiveRoot ℚ F (Set.mem_singleton n) hn.ne'
  obtain ⟨v,pv⟩ := exists_isPrimitiveRoot Golden E (Set.mem_singleton n) hn.ne'
  obtain ⟨f,_⟩ := conductor_embedding hn pz pv
  have rf : Module.finrank ℚ F=n.totient := IsCyclotomicExtension.finrank F (cyclotomic.irreducible_rat hn)
  change Module.finrank ℚ E=_
  by_cases five : 5∣n
  · obtain ⟨ι⟩ := golden_embedding hn five pz
    obtain ⟨rev⟩ := phase_embedding_of_golden hn ι pz
    rw [if_pos five,one_mul,←rf]
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (f:=rev.toLinearMap) rev.injective)
      (LinearMap.finrank_le_finrank_of_injective (f:=f.toLinearMap) f.injective)
  · rw [if_neg five]
    have root : aeval v (cyclotomic n Golden)=0 := by
      rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic];exact pv.isRoot_cyclotomic hn
    have lim : Module.finrank Golden E ≤ n.totient := by
      rw [(pv.powerBasis Golden).finrank,IsPrimitiveRoot.powerBasis_dim,←natDegree_cyclotomic n Golden]
      exact natDegree_le_of_dvd (minpoly.dvd Golden v root) (cyclotomic.monic n Golden).ne_zero
    have upper : Module.finrank ℚ E ≤ 2*n.totient := by
      rw [←Module.finrank_mul_finrank ℚ Golden E,QuadraticAlgebra.finrank_eq_two]
      exact Nat.mul_le_mul_left 2 lim
    let : Algebra F E := f.toRingHom.toAlgebra
    let : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq fun q => (f.commutes q).symm
    let : FiniteDimensional F E := Module.Finite.right ℚ F E
    have rel : 2 ≤ Module.finrank F E := by
      have pos := Module.finrank_pos (R:=F) (M:=E)
      by_contra! small
      have one : Module.finrank F E=1 := by omega
      obtain ⟨w,hw⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one).2
        (algebraMap Golden E (2*phi-1))
      apply no_five_square (F:=F) hn five
      refine ⟨w,f.injective ?_⟩
      change (algebraMap F E) (w^2)=(algebraMap F E) 5
      rw [map_pow,hw,←map_pow,map_ofNat]
      have eq : (2*phi-1)^2=(5:Golden) := by
        have ph : phi*phi=phi+1 := by simp [phi,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
        linear_combination 4*ph
      rw [eq,map_ofNat]
    exact le_antisymm upper (by
      rw [←Module.finrank_mul_finrank ℚ F E,rf,mul_comm 2]
      exact Nat.mul_le_mul_left _ rel)

#print axioms golden_phase_degree
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
