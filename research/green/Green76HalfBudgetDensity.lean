import Green76WeightedNetLimit
import Green76LinearAuxiliarySites

/-! Half-budget thresholds for the weak, penalized and strong problems. -/

namespace Green76HalfBudgetDensity

open Finset Green76 Green76TranslatedRectangleNets Green76SeparatedNetProfiles
  Green76WeightedNetLimit Green76LinearAuxiliarySites

/-- Uniform half-size budget with an additional charge per auxiliary point. -/
def Half (k c : ℕ) : Prop :=
  ∀ A : Finset Point, ∃ B, cost c A B ≤ A.card/2 ∧ HitsRichRectangles k A B

theorem finite_iff {k c : ℕ} (hk : 0 < k) :
    Half k c ↔ ∀ n, worst k c n ≤ n/2 := by
  constructor
  · intro half n
    obtain ⟨A,card,forced⟩ := attained (k := k) (c := c) (n := n) hk
    obtain ⟨B,cheap,hit⟩ := half A
    exact (forced B hit).trans (card ▸ cheap)
  · intro bound A
    by_contra! fail
    have h : Forces k c A.card (A.card/2+1) := by
      refine ⟨A,rfl,?_⟩
      intro B hit
      by_contra! cheap
      exact fail B (by omega) hit
    exact (Nat.not_succ_le_self _) ((le_worst hk h).trans (bound _))

theorem density_iff {k c : ℕ} (hk : 0 < k) : Half k c ↔ density k c ≤ 1/2 := by
  rw [finite_iff hk]
  constructor
  · intro bound
    apply csSup_le (Set.nonempty_Ici.image _)
    rintro _ ⟨n,hn,rfl⟩
    have hn₁ : 1 ≤ n := hn
    have h : 2 * worst k c n ≤ n := by have := bound n; omega
    apply (div_le_iff₀ (by exact_mod_cast hn₁ : (0:ℝ) < n)).mpr
    have cast : 2*(worst k c n : ℝ) ≤ n := by exact_mod_cast h
    linarith
  · intro h n
    rcases n.eq_zero_or_pos with rfl|pos
    · exact bound hk (attained hk)
    · have r := (ratio_le hk c pos).trans h
      have cast := (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < n)).mp r
      have q : 2*(worst k c n : ℝ) ≤ n := by linarith
      have q' : 2*worst k c n ≤ n := by exact_mod_cast q
      omega

theorem weak_iff {k : ℕ} (hk : 0 < k) :
    (∀ A : Finset Point, ∃ B, B.card ≤ A.card/2 ∧ HitsRichRectangles k A B) ↔
      density k 0 ≤ 1/2 := by
  simpa [Half,cost] using (density_iff (c := 0) hk)

/-- At fixed positive richness, strong nets meet the uniform half budget
exactly when every integer penalty meets it in the limiting cost. -/
theorem strong_iff {k : ℕ} (hk : 0 < k) :
    (∀ A : Finset Point, ∃ B ⊆ A, B.card ≤ A.card/2 ∧ HitsRichRectangles k A B) ↔
      ∀ c, density k c ≤ 1/2 := by
  constructor
  · intro strong c
    apply (density_iff hk).mp
    intro A
    obtain ⟨B,sub,size,hit⟩ := strong A
    exact ⟨B,by simpa [cost,sdiff_eq_empty_iff_subset.mpr sub] using size,hit⟩
  · intro bounds A
    obtain ⟨B,small,hit⟩ := (density_iff hk).mpr (bounds (A.card+1)) A
    have sub : B ⊆ A := by
      by_contra bad
      obtain ⟨x,hx,out⟩ := Finset.not_subset.mp bad
      have pos : 1 ≤ (B \ A).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,out⟩⟩
      have scale : A.card+1 ≤ (A.card+1)*(B \ A).card := by
        simpa using Nat.mul_le_mul_left (A.card+1) pos
      unfold cost at small
      omega
    exact ⟨B,sub,(Nat.le_add_right _ _).trans small,hit⟩

/-- The unspecified-threshold question is equivalent to one positive
threshold with unpenalized limiting density at most one half. -/
theorem exists_constant_iff :
    (∃ k : ℕ, ∀ A : Finset Point, ∃ B, B.card ≤ A.card/2 ∧ HitsRichRectangles k A B) ↔
      ∃ k : ℕ, 0 < k ∧ density k 0 ≤ 1/2 := by
  constructor
  · rintro ⟨k,unif⟩
    have pos : 0 < k := by
      by_contra! bad
      have e : k=0 := by omega
      subst k
      obtain ⟨B,_,hit⟩ := unif ∅
      exact not_hitsRichRectangles_zero ∅ B hit
    exact ⟨k,pos,(weak_iff pos).mp unif⟩
  · rintro ⟨k,pos,low⟩
    exact ⟨k,(weak_iff pos).mpr low⟩

end Green76HalfBudgetDensity

#print axioms Green76HalfBudgetDensity.Half
#print axioms Green76HalfBudgetDensity.finite_iff
#print axioms Green76HalfBudgetDensity.density_iff
#print axioms Green76HalfBudgetDensity.weak_iff
#print axioms Green76HalfBudgetDensity.strong_iff
#print axioms Green76HalfBudgetDensity.exists_constant_iff
