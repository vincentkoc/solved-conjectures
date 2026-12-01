import CunninghamJonesFourthSmoothBox
import CunninghamJonesFourthInitialRays
import CunninghamJonesFourthSevenTimes107
import CunninghamJonesFourthExceptionalClass

/-! Complete ternary and quinary degree progressions, and a simultaneous reduction
for every smooth value of the degree plus one. -/
namespace CunninghamChain.CyclicJones

theorem complete_rays (a : ℕ) : Good (30*3^a-1) ∧ Good (30*5^a-1) := by
  have pos₃ : 0<3^a := by positivity
  have pos₅ : 0<5^a := by positivity
  constructor
  · by_contra red
    have eq : 30*3^a-1+1=30*smoothPart 0 a 0 := by simp [smoothPart];omega
    exact red (ternary_initial (smooth_box eq red).2.1)
  · by_contra red
    have eq : 30*5^a-1+1=30*smoothPart 0 0 a := by simp [smoothPart];omega
    by_cases two : a=2
    · subst a;exact red degree_749
    · exact red (quinary_initial (smooth_box eq red).2.2 two)

theorem all_smooth_degrees {j a b c : ℕ} (hj : 0<j) (deg : j+1=smoothPart a b c)
    (red : ¬Good j) :
    j=9 ∨ (1≤a ∧ a≤14 ∧ 1≤b ∧ b≤6 ∧ 1≤c ∧ c≤4) := by
  rcases jones_fourth_reducible_degree hj red with e|cls
  · exact Or.inl e
  right
  rw [deg] at cls
  have d₂ := (show 2∣30 by decide).trans cls
  have d₃ := (show 3∣30 by decide).trans cls
  have d₅ := (show 5∣30 by decide).trans cls
  cases a with
  | zero =>
    have co : Nat.Coprime 2 (smoothPart 0 b c) := by
      simpa [smoothPart] using ((show Nat.Coprime 2 3 by decide).pow_right b).mul_right
        ((show Nat.Coprime 2 5 by decide).pow_right c)
    exact False.elim ((Nat.prime_two.coprime_iff_not_dvd.mp co) d₂)
  | succ a =>
    cases b with
    | zero =>
      have co : Nat.Coprime 3 (smoothPart (a+1) 0 c) := by
        simpa [smoothPart] using ((show Nat.Coprime 3 2 by decide).pow_right (a+1)).mul_right
          ((show Nat.Coprime 3 5 by decide).pow_right c)
      exact False.elim ((Nat.prime_three.coprime_iff_not_dvd.mp co) d₃)
    | succ b =>
      cases c with
      | zero =>
        have co : Nat.Coprime 5 (smoothPart (a+1) (b+1) 0) := by
          simpa [smoothPart] using ((show Nat.Coprime 5 2 by decide).pow_right (a+1)).mul_right
            ((show Nat.Coprime 5 3 by decide).pow_right (b+1))
        exact False.elim (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mp co) d₅)
      | succ c =>
        have eq : j+1=30*smoothPart a b c := by rw [deg];simp only [smoothPart,pow_succ];ring
        obtain ⟨A,B,C⟩ := smooth_box eq red
        omega

theorem finite_smooth_test :
    (∀ a b c : ℕ, Good (30*smoothPart a b c-1)) ↔
    (∀ a≤13, ∀ b≤5, ∀ c≤3, Good (30*smoothPart a b c-1)) := by
  constructor
  · exact fun h a _ b _ c _ => h a b c
  · intro h a b c
    by_contra red
    have pos := smooth_positive a b c
    have eq : 30*smoothPart a b c-1+1=30*smoothPart a b c := by omega
    obtain ⟨A,B,C⟩ := smooth_box eq red
    exact red (h a A b B c C)

#print axioms complete_rays
#print axioms all_smooth_degrees
#print axioms finite_smooth_test
end CunninghamChain.CyclicJones
