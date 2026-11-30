import CarmichaelTotientIntervalMultiplicity

/-! # Uniform relative frequencies in the original Carmichael totient question -/

open Finset Real Filter
namespace CarmichaelTotient.LocalMultiplicities

theorem uniform_frequency {a c ε : ℝ} (an : 0 ≤ a) (cn : 0 ≤ c) (ep : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ A : ℕ, (A:ℝ) ≤ H*(log H)^c →
      ((exceptions a A H).card:ℝ) ≤ ε*H := by
  obtain ⟨B,bp,loss⟩ := translated_loss an cn
  filter_upwards [loss,loglog_growth.eventually_ge_atTop (B/ε)] with H l big A shift
  have prod := (div_le_iff₀ ep).mp big
  have cut := l A shift
  let E : ℝ := (exceptions a A H).card
  have en : 0 ≤ E := Nat.cast_nonneg _
  change E*log (log H) ≤ B*H at cut
  change E ≤ ε*H
  have h : E*B ≤ (ε*H)*B := by
    calc
      _ ≤ E*(log (log H)*ε) := mul_le_mul_of_nonneg_left prod en
      _ = (E*log (log H))*ε := by ring
      _ ≤ (B*H)*ε := mul_le_mul_of_nonneg_right cut ep.le
      _ = _ := by ring
  exact (mul_le_mul_iff_left₀ bp).mp h

open scoped Classical in
noncomputable def originalFailures (A H : ℕ) : Finset ℕ :=
  (interval A H).filter (fun n ↦ ¬CarmichaelTotientFor n)

theorem failure_subset (A H : ℕ) : originalFailures A H ⊆ exceptions 0 A H := by
  classical
  intro n hn
  obtain ⟨mem,fail⟩ := mem_filter.mp hn
  have empty : (partners A H n).erase n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨ne,inc⟩ := mem_erase.mp hm
    exact fail ⟨m,ne,(mem_filter.mp inc).2⟩
  exact mem_filter.mpr ⟨mem,by simp [empty]⟩

theorem original_failure_count {c : ℝ} (cn : 0 ≤ c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop, ∀ A : ℕ, (A:ℝ) ≤ H*(log H)^c →
      ((originalFailures A H).card:ℝ)*log (log H) ≤ B*H := by
  obtain ⟨B,bp,loss⟩ := translated_loss (a:=0) le_rfl cn
  refine ⟨B,bp,?_⟩
  filter_upwards [loss,loglog_growth.eventually_ge_atTop 0] with H l nonneg A shift
  have small : ((originalFailures A H).card:ℝ) ≤ (exceptions 0 A H).card := by
    exact_mod_cast card_le_card (failure_subset A H)
  exact (mul_le_mul_of_nonneg_right small nonneg).trans (l A shift)

end CarmichaelTotient.LocalMultiplicities

#print axioms CarmichaelTotient.LocalMultiplicities.uniform_frequency
#print axioms CarmichaelTotient.LocalMultiplicities.failure_subset
#print axioms CarmichaelTotient.LocalMultiplicities.original_failure_count
