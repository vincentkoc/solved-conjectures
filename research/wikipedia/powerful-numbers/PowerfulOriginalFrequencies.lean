import PowerfulMarkHistogram
import PowerfulFloorVariation

/-! Original event probabilities and the hypotheses supplied by the classical counting theorems. -/

set_option pp.fullNames true
open Real Finset

namespace PowerfulNumbersDensity.SquarefreeLaw

structure CountInput : Prop where
  powers : ∀ a b : ℕ, (a^2*b^3).Powerful
  unique : ∀ {a b c d : ℕ}, 0<a → 0<c → Squarefree b → Squarefree d →
    a^2*b^3=c^2*d^3 → a=c ∧ b=d
  exists_part : ∀ {n : ℕ}, 0<n → n.Powerful → ∃ b, HasPart n b
  summable : Summable weight
  sum_eq : A = ∑' b, weight b
  tail : ∀ K : ℕ, 1 ≤ K → (∑' i : ℕ, weight (i+(K+1))) ≤ 2/√(K:ℝ)
  count_error : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |(Q x:ℝ) - A*x^((1:ℝ)/2) - B*x^((1:ℝ)/3)| ≤ C*x^((1:ℝ)/6)

noncomputable def observed (x : ℝ) (E : Set ℕ) : ℝ := (marked x E : ℝ)/(Q x : ℝ)
noncomputable def limiting (E : Set ℕ) : ℝ := mass weight E / A
noncomputable def variation (x : ℝ) : ℝ := sSup (Set.range fun E : Set ℕ => |observed x E-limiting E|)

theorem positive_A (H : CountInput) : 0 < A := by
  rw [H.sum_eq]
  have h := H.summable.le_tsum 1 (fun j _ => weight_nonneg j)
  simpa [weight] using lt_of_lt_of_le (by norm_num [weight] : 0 < weight 1) h

theorem total_rounded (H : CountInput) {x : ℝ} (hx : 0 ≤ x) :
    (Q x:ℝ) = ∑' b, rounded (√x) weight b := by
  simpa [marks_all H.exists_part, mass] using histogram hx Set.univ H.powers H.unique

theorem positive_Q (H : CountInput) {x : ℝ} (hx : 1 ≤ x) : 0 < (Q x:ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  rw [total_rounded H hx0]
  have hr := rounded_summable H.summable weight_nonneg (sqrt_nonneg x)
  have h := hr.le_tsum 1 (fun _ _ => Nat.cast_nonneg _)
  apply lt_of_lt_of_le _ h
  have hs : (1:ℝ) ≤ √x := (Real.le_sqrt (by norm_num) hx0).2 (by simpa)
  simp [rounded, weight]
  exact Nat.le_floor (by simpa using hs : ((1:ℕ):ℝ) ≤ √x)

theorem observed_eq (H : CountInput) {x : ℝ} (hx : 0 ≤ x) (E : Set ℕ) :
    observed x E = probability (rounded (√x) weight) E := by
  rw [observed, histogram hx E H.powers H.unique, total_rounded H hx, probability]

theorem limiting_eq (H : CountInput) (E : Set ℕ) : limiting E = probability weight E := by
  rw [limiting, H.sum_eq, probability]

theorem variation_eq (H : CountInput) {x : ℝ} (hx : 0 ≤ x) :
    variation x = distance (rounded (√x) weight) weight := by
  simp only [variation, distance, observed_eq H hx, limiting_eq H]

theorem limit_tail (H : CountInput) {K : ℕ} (hK : 1 ≤ K) :
    limiting ((↑(range (K+1)) : Set ℕ)ᶜ) ≤ 2/√(K:ℝ)/A := by
  have h := mass_complement H.summable (↑(range (K+1)) : Set ℕ)
  rw [mass_initial] at h
  have h' := H.summable.sum_add_tsum_nat_add (K+1)
  apply div_le_div_of_nonneg_right _ (positive_A H).le
  linarith [H.tail K hK]

#print axioms PowerfulNumbersDensity.SquarefreeLaw.total_rounded
#print axioms PowerfulNumbersDensity.SquarefreeLaw.observed_eq
#print axioms PowerfulNumbersDensity.SquarefreeLaw.variation_eq
#print axioms PowerfulNumbersDensity.SquarefreeLaw.limit_tail

end PowerfulNumbersDensity.SquarefreeLaw
