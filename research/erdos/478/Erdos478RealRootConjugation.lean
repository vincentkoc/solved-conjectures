import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-! Complex conjugation on a normal number field fixes every root of a
rational polynomial that splits over the reals, and inverts roots of unity. -/
namespace Erdos478.OppositeClasses
open Polynomial NumberField Complex
open scoped ComplexConjugate
noncomputable section

theorem real_root_fixed (g : ℤ[X]) (hg : g.Monic) (hs : (g.map (Int.castRingHom ℝ)).Splits)
    (z : ℂ) (hz : (g.map (Int.castRingHom ℂ)).IsRoot z) : conj z=z := by
  have map_eq : (g.map (Int.castRingHom ℝ)).map Complex.ofRealHom=g.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map]
    congr 1
  obtain ⟨r,hr⟩ := hs.mem_range_of_isRoot (hg.map _).ne_zero (map_eq.symm ▸ hz)
  change (r:ℂ)=z at hr
  rw [←hr,Complex.conj_ofReal]

theorem torsion_inverted {n : ℕ} (hn : n≠0) {z : ℂ} (hz : z^n=1) : conj z=z⁻¹ := by
  have norm := Complex.norm_eq_one_of_pow_eq_one hz hn
  have mul : z*conj z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm];norm_num
  exact eq_inv_of_mul_eq_one_left (mul_comm z _ ▸ mul)

theorem field_conjugation (K : Type*) [Field K] [NumberField K] [Normal ℚ K] :
    ∃ j : K ≃ₐ[ℚ] K, ∃ emb : K →ₐ[ℚ] ℂ, ∀ x,emb (j x)=conj (emb x) := by
  let e : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Algebra K ℂ := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  let τ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  exact ⟨τ.restrictNormal K,e,fun x ↦ τ.restrictNormal_commutes K x⟩

#print axioms real_root_fixed
#print axioms torsion_inverted
#print axioms field_conjugation
end
end Erdos478.OppositeClasses
