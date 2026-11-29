import Erdos478ForecastMajorization
import Erdos478UniformListFrequency

/-! # Uniform ordinary-prime comparison with the largest binary-product atoms -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap GapDensity GapSieve LocalWitness SplittingDensity
open Filter Topology
open scoped Classical
noncomputable section

theorem prime_law_majorization {ι : Type*} [Fintype ι] {J : ℕ} (P : ι → Forecast) {s : Finset ℕ}
    (good : ∀ l∈s, l.Prime ∧ broad l ∧ 3<l ∧ l≤J) :
    listLaw J P s ≤ ForecastAtoms.best s (Fintype.card ι) := by
  let K := FieldOf (Icc 2 J)
  let : Normal ℚ K := SplittingField.instNormal _
  have inside (l) (h : l∈s) := And.intro (good l h).1.two_le (good l h).2.2.2
  rw [model_listLaw P inside]
  exact menu_majorization K P s (fun l h => ⟨(good l h).1,(good l h).2.1,(good l h).2.2.1⟩)
    (fun l h i hi hil => gap_splits (fun k hk => by have := (mem_Icc.mp hk).1;omega)
      (mem_Icc.mpr ⟨hi,hil.trans (inside l h).2⟩))

theorem majorization_frequency (pit : DegreeOnePrimeIdealTheorem) (J : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (L : ℕ) (P : Fin L → Forecast) (s : Finset ℕ),
      (∀ l∈s, l.Prime ∧ broad l ∧ 3<l ∧ l≤J) →
      fraction X (covered P s)<ForecastAtoms.best s L+ε := by
  filter_upwards [uniform_profile_frequency pit (s:=Icc 2 J) (fun _ h => (mem_Icc.mp h).1) ep] with X all
  intro L P s good
  let E (a : Icc 2 J → ℕ) := ∃ i, errors s (P i) (extend (Icc 2 J) a)=0
  have exactEvent : realizes (Icc 2 J) E=covered P s := by
    funext p
    apply propext
    apply exists_congr
    intro i
    rw [errors_extend (P i) (fun k => (endpoints k p).card) (fun l hl => ⟨(good l hl).1.two_le,(good l hl).2.2.2⟩)]
    rfl
  have h := (abs_lt.mp (all E)).2
  rw [exactEvent] at h
  change fraction X (covered P s)-listLaw J P s<ε at h
  have cap := prime_law_majorization P good
  rw [Fintype.card_fin] at cap
  linarith only [h,cap]

#print axioms prime_law_majorization
#print axioms majorization_frequency
end
end Erdos478.CollisionPatterns
