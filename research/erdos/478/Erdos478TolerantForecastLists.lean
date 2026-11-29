import Erdos478MovingForecastLists
import Erdos478NestedForecastBudgets

/-! # Lists with a bounded number of erroneous factorial-gap predictions -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BinaryGap BandWeights GapSieve GapDensity SplittingDensity FirstCollision
open scoped Classical
noncomputable section

def withinErrors {ι : Type*} (M : ℕ) (P : ι → Forecast) (s : Finset ℕ) (p : ℕ) : Prop :=
  ∃ i, primeErrors s (P i) p≤M

theorem errors_band_add (P : Forecast) (p : ℕ) {H J : ℕ} (hle : H≤J) :
    primeErrors (forecastBand H J) P p+primeErrors (eligible H) P p=primeErrors (eligible J) P p := by
  let f := mistake P (fun k => (endpoints k p).card)
  have eq : (forecastBand H J).filter f=(eligible J).filter f \ (eligible H).filter f := by
    ext l
    simp only [forecastBand,mem_filter,Finset.mem_sdiff]
    tauto
  unfold primeErrors errors
  change ((forecastBand H J).filter f).card+_=_
  rw [eq]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ (eligible_mono hle))

theorem split_error_cover {ι : Type*} (M : ℕ) (P : ι → Forecast) {H J : ℕ} (hle : H≤J) (p : ℕ) :
    withinErrors (M+1) P (eligible J) p → withinErrors M P (eligible H) p ∨ covered P (forecastBand H J) p := by
  rintro ⟨i,hi⟩
  by_cases low : primeErrors (eligible H) (P i) p≤M
  · exact Or.inl ⟨i,low⟩
  · have h := errors_band_add (P i) p hle
    exact Or.inr ⟨i,by omega⟩

/-- Expose M+1 disjoint consecutive bands. Any surviving index with at most M
errors is perfect on at least one band. Indices read the entire earlier history. -/
theorem tolerant_list_bound (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {β : ℝ} (hp : 0<β) (h1 : β<1) (M : ℕ) {b L : ℕ → ℕ} (hb : Tendsto b atTop atTop)
    (size : belowExponent b L (β^(M+1))) {R : ℝ} (hR : ((M:ℝ)+1)*β^(1/3:ℝ)<R) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ P : Fin (L n) → Forecast,
      fraction X (withinErrors M P (eligible (b n)))<R := by
  induction M generalizing b L R with
  | zero =>
    have bound := moving_list_bound pit input ((listCut_growth hp).comp hb) hb
      (hb.eventually (listCut_le h1.le)) hp h1 ((log_listCut hp).comp hb)
      (budget_fee hb hp (by simpa using size)) (by simpa using hR)
    filter_upwards [bound] with n hn
    filter_upwards [hn] with X hx
    intro P
    have zero : withinErrors 0 P (eligible (b n))=covered P (eligible (b n)) := by
      funext p
      simp only [withinErrors,covered,Nat.le_zero]
    rw [zero]
    exact hx P
  | succ M ih =>
    let a (n) := listCut β (b n)
    let u := β^(1/3:ℝ)
    let δ := (R-((M:ℝ)+2)*u)/3
    have gap : ((M:ℝ)+2)*u<R := by simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using hR
    have pos : 0<δ := by dsimp [δ]; linarith
    have lowSize : belowExponent a L (β^(M+1)) :=
      smaller_budget hb hp (by simpa only [pow_succ'] using size)
    have highSize : belowExponent b L β := by
      obtain ⟨τ,t,h,cut⟩ := size
      have one : β^(M+1)≤1 := pow_le_one₀ hp.le h1.le
      exact ⟨τ,t,h.trans_le (by rw [pow_succ']; simpa using mul_le_mul_of_nonneg_left one hp.le),cut⟩
    have hle := hb.eventually (listCut_le h1.le)
    have low := ih ((listCut_growth hp).comp hb) lowSize (show ((M:ℝ)+1)*u<((M:ℝ)+1)*u+δ by linarith)
    have high := moving_band_bound pit input ((listCut_growth hp).comp hb) hb hle hp h1
      ((log_listCut hp).comp hb) (budget_fee hb hp highSize) (show u<u+δ by linarith)
    filter_upwards [low,high,hle] with n hn hm sub
    filter_upwards [hn,hm] with X lo hi
    intro P
    have cover := fraction_cover X _ _ _ (fun p _ => split_error_cover M P sub p)
    have lo' := lo P
    have hi' := hi P
    change fraction X (withinErrors M P (eligible (a n)))<((M:ℝ)+1)*u+δ at lo'
    change fraction X (covered P (forecastBand (a n) (b n)))<u+δ at hi'
    change fraction X (withinErrors (M+1) P (eligible (b n)))≤
      fraction X (withinErrors M P (eligible (a n)))+fraction X (covered P (forecastBand (a n) (b n))) at cover
    dsimp [δ] at lo' hi'
    linarith only [cover,lo',hi',gap]

#print axioms errors_band_add
#print axioms split_error_cover
#print axioms tolerant_list_bound
end
end Erdos478.CollisionPatterns
