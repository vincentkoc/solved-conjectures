import CunninghamJonesQuarticSplitting
import CunninghamJonesQuarticSextic
import CunninghamJonesDyadicEvaluation

/-! Every positive shift except one and twelve has the full symmetric root action. -/
namespace CunninghamChain.QuarticGalois
open Polynomial Module
noncomputable section

def allRootPermutations (P : ℚ[X]) : Prop :=
  let _ : Fact ((P.map (algebraMap ℚ P.SplittingField)).Splits) := ⟨SplittingField.splits P⟩
  Function.Bijective (Gal.galActionHom P P.SplittingField)

theorem quartic_eq_jones (m : ℕ) : (jonesSumPolynomial m 4).map (Int.castRingHom ℚ)=quartic (m:ℚ) := by
  simp [jonesSumPolynomial,quartic,Finset.sum_range_succ]
  ring

theorem positive_shift_group {m : ℕ} (hp : 0 < m) (h₁ : m≠1) (h₁₂ : m≠12) :
    let P := (jonesSumPolynomial m 4).map (Int.castRingHom ℚ)
    finrank ℚ P.SplittingField=24 ∧ allRootPermutations P := by
  have qi := (jones_quartic_irreducible_iff hp).mpr h₁₂
  rw [quartic_eq_jones] at qi ⊢
  have ri := resolvent_irreducible (m:=(m:ℤ)) (by omega) (by omega) (by omega)
  have castm : ((m : ℤ) : ℚ)=(m : ℚ) := Int.cast_natCast m
  rw [←castm] at qi ⊢
  exact full_action qi ri

theorem odd_jones_group {t : ℕ} (ht : Odd t) :
    let P := (jonesSumPolynomial (jonesConstant t) 4).map (Int.castRingHom ℚ)
    finrank ℚ P.SplittingField=24 ∧ allRootPermutations P := by
  have oddpos : 0<t := by obtain ⟨k,rfl⟩ := ht;omega
  have h := JonesDyadic.constant_residue oddpos ht
  apply positive_shift_group <;> omega

#print axioms quartic_eq_jones
#print axioms positive_shift_group
#print axioms odd_jones_group
end
end CunninghamChain.QuarticGalois
